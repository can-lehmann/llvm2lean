abbrev Ptr := Nat × BitVec 64

def Ptr.null : Ptr := (0, 0)

opaque Ptr.addrs : Nat → BitVec 64

def Ptr.addr (ptr : Ptr) : BitVec 64 :=
  if ptr.1 = 0 then ptr.2 else Ptr.addrs ptr.1 + ptr.2

structure Mem where
  regions : Nat → Unit ⊕ (BitVec 64 → BitVec 8 ⊕ Ptr)
  next : Nat

instance : Inhabited Mem := ⟨⟨fun _ => Sum.inl (), 1⟩⟩

def Mem.cell (mem : Mem) (ptr : Ptr) : BitVec 8 ⊕ Ptr :=
  (mem.regions ptr.1).elim (fun _ => Sum.inl 0) (fun region => region ptr.2)

def Mem.write (mem : Mem) (ptr : Ptr) (size : Nat) (cell : Nat → BitVec 8 ⊕ Ptr) : Mem :=
  { mem with regions := fun id =>
    if id = ptr.1 then
      (mem.regions id).map (fun u => u) (fun region offset => if (offset - ptr.2).toNat < size then cell (offset - ptr.2).toNat else region offset)
    else
      mem.regions id }

def Mem.load (mem : Mem) (ptr : Ptr) (w : Nat) : BitVec w :=
  BitVec.ofNat w ((List.range ((w + 7) / 8)).foldr (fun i acc => ((mem.cell (ptr.1, ptr.2 + BitVec.ofNat 64 i)).elim id (fun _ => 0)).toNat + acc * 256) 0)

def Mem.store {w : Nat} (mem : Mem) (ptr : Ptr) (value : BitVec w) : Mem :=
  mem.write ptr ((w + 7) / 8) (fun i => Sum.inl (BitVec.setWidth 8 (value >>> (8 * i))))

def Mem.loadPtr (mem : Mem) (ptr : Ptr) : Ptr :=
  (mem.cell ptr).elim (fun _ => Ptr.null) id

def Mem.storePtr (mem : Mem) (ptr : Ptr) (value : Ptr) : Mem :=
  mem.write ptr 8 (fun _ => Sum.inr value)

def Mem.malloc (mem : Mem) (_size : BitVec 64) : Mem × Ptr :=
  ({ regions := fun id => if id = mem.next then Sum.inr (fun _ => Sum.inl 0) else mem.regions id, next := mem.next + 1 }, (mem.next, 0))

def Mem.free (mem : Mem) (ptr : Ptr) : Mem :=
  { mem with regions := fun id => if id = ptr.1 then Sum.inl () else mem.regions id }

def Mem.memmove (mem : Mem) (dst src : Ptr) (size : BitVec w) : Mem :=
  mem.write dst size.toNat (fun i => mem.cell (src.1, src.2 + BitVec.ofNat 64 i))

def Mem.memcpy (mem : Mem) (dst src : Ptr) (size : BitVec w) : Mem :=
  mem.memmove dst src size

def Mem.memset (mem : Mem) (dst : Ptr) (value : BitVec 8) (size : BitVec w) : Mem :=
  mem.write dst size.toNat (fun _ => Sum.inl value)

theorem Mem.cell_write (mem : Mem) (ptr target : Ptr) (size : Nat) (cell : Nat → BitVec 8 ⊕ Ptr) :
    (mem.write ptr size cell).cell target =
      if target.1 = ptr.1 ∧ (mem.regions target.1).isRight ∧ (target.2 - ptr.2).toNat < size then
        cell (target.2 - ptr.2).toNat
      else
        mem.cell target := by
  unfold Mem.cell Mem.write
  by_cases h : target.1 = ptr.1 <;> cases hr : mem.regions target.1 <;> simp_all

theorem Mem.regions_write_ne (mem : Mem) (ptr : Ptr) (size : Nat) (cell : Nat → BitVec 8 ⊕ Ptr) (id : Nat)
    (h : id ≠ ptr.1) :
    (mem.write ptr size cell).regions id = mem.regions id := by
  simp [Mem.write, h]

theorem Mem.isRight_regions_write (mem : Mem) (ptr : Ptr) (size : Nat) (cell : Nat → BitVec 8 ⊕ Ptr) (id : Nat)
    (h : (mem.regions id).isRight) :
    ((mem.write ptr size cell).regions id).isRight := by
  unfold Mem.write
  by_cases hid : id = ptr.1 <;> cases hr : mem.regions id <;> simp_all

theorem Mem.next_write (mem : Mem) (ptr : Ptr) (size : Nat) (cell : Nat → BitVec 8 ⊕ Ptr) :
    (mem.write ptr size cell).next = mem.next := rfl

theorem Mem.regions_store_ne (mem : Mem) (ptr : Ptr) (value : BitVec w) (id : Nat) (h : id ≠ ptr.1) :
    (mem.store ptr value).regions id = mem.regions id :=
  Mem.regions_write_ne _ _ _ _ _ h

theorem Mem.isRight_regions_store (mem : Mem) (ptr : Ptr) (value : BitVec w) (id : Nat)
    (h : (mem.regions id).isRight) :
    ((mem.store ptr value).regions id).isRight :=
  Mem.isRight_regions_write _ _ _ _ _ h

theorem Mem.next_store (mem : Mem) (ptr : Ptr) (value : BitVec w) :
    (mem.store ptr value).next = mem.next := rfl

theorem Mem.load_congr {mem mem' : Mem} {ptr : Ptr} {w : Nat}
    (h : ∀ i < (w + 7) / 8, mem.cell (ptr.1, ptr.2 + BitVec.ofNat 64 i) = mem'.cell (ptr.1, ptr.2 + BitVec.ofNat 64 i)) :
    mem.load ptr w = mem'.load ptr w := by
  unfold Mem.load
  congr 1
  replace h : ∀ i ∈ List.range ((w + 7) / 8), _ := fun i hi => h i (List.mem_range.mp hi)
  generalize List.range ((w + 7) / 8) = l at h
  induction l with
  | nil => rfl
  | cons i l ih => simp_all

theorem Mem.load_write_of_disjoint (mem : Mem) (ptr target : Ptr) (size : Nat) (cell : Nat → BitVec 8 ⊕ Ptr) (w : Nat)
    (h : ∀ i < (w + 7) / 8, target.1 = ptr.1 → size ≤ (target.2 + BitVec.ofNat 64 i - ptr.2).toNat) :
    (mem.write ptr size cell).load target w = mem.load target w := by
  apply Mem.load_congr
  intro i hi
  rw [Mem.cell_write, ite_eq_right_iff]
  intro hc
  exact absurd hc.2.2 (Nat.not_lt.mpr (h i hi hc.1))

theorem Mem.load_store_of_disjoint (mem : Mem) (ptr target : Ptr) (value : BitVec w) (w' : Nat)
    (h : ∀ i < (w' + 7) / 8, target.1 = ptr.1 → (w + 7) / 8 ≤ (target.2 + BitVec.ofNat 64 i - ptr.2).toNat) :
    (mem.store ptr value).load target w' = mem.load target w' :=
  Mem.load_write_of_disjoint _ _ _ _ _ _ h

theorem Mem.load_store (mem : Mem) (ptr : Ptr) (value : BitVec w) (w' : Nat)
    (halloc : (mem.regions ptr.1).isRight) (hw : (w' + 7) / 8 ≤ (w + 7) / 8) (hsize : (w' + 7) / 8 ≤ 2 ^ 64) :
    (mem.store ptr value).load ptr w' = value.setWidth w' := by
  have bytes (f : Nat → Nat) (y n : Nat) (h : ∀ i < n, f i = y / 256 ^ i % 256) :
      (List.range n).foldr (fun i acc => f i + acc * 256) 0 = y % 256 ^ n := by
    induction n generalizing f y with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, ih _ (y / 256) (fun i hi => by simp [h (i + 1) (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ']),
        h 0 (by omega), Nat.pow_succ', Nat.mod_mul]
      simp [Nat.mul_comm]
  unfold Mem.load
  rw [bytes _ value.toNat]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    apply Nat.mod_mod_of_dvd
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    exact Nat.pow_dvd_pow 2 (by omega)
  · intro i hi
    have hoffset : ptr.2 + BitVec.ofNat 64 i - ptr.2 = BitVec.ofNat 64 i := by bv_omega
    rw [Mem.store, Mem.cell_write, hoffset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), ite_eq_left ⟨rfl, halloc, by omega⟩]
    simp [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

@[simp] theorem Mem.load_store_self (mem : Mem) (ptr : Ptr) (value : BitVec w)
    (halloc : (mem.regions ptr.1).isRight) (hsize : (w + 7) / 8 ≤ 2 ^ 64) :
    (mem.store ptr value).load ptr w = value := by
  simpa using Mem.load_store mem ptr value w halloc (Nat.le_refl _) hsize

theorem Mem.load_store_index_ne (mem : Mem) (base : Ptr) (n i j : BitVec 64) (value : BitVec w) (w' : Nat)
    (hw : (w + 7) / 8 ≤ n.toNat) (hw' : (w' + 7) / 8 ≤ n.toNat) (hij : i ≠ j)
    (hi : n.toNat * (i.toNat + 1) ≤ 2 ^ 64) (hj : n.toNat * (j.toNat + 1) ≤ 2 ^ 64) :
    (mem.store (base.1, base.2 + n * j) value).load (base.1, base.2 + n * i) w' = mem.load (base.1, base.2 + n * i) w' := by
  apply Mem.load_store_of_disjoint
  intro k hk _
  have hsep : i.toNat + 1 ≤ j.toNat ∨ j.toNat + 1 ≤ i.toNat := by bv_omega
  replace hsep := hsep.imp (Nat.mul_le_mul_left n.toNat) (Nat.mul_le_mul_left n.toNat)
  simp only [Nat.mul_add, Nat.mul_one] at hsep hi hj
  bv_omega

def LLVM.ctpop (x : BitVec w) : BitVec w :=
  BitVec.ofNat w ((List.range w).countP (fun i => x.getLsbD i))

def LLVM.umin (x y : BitVec w) : BitVec w := if x.ult y then x else y
def LLVM.umax (x y : BitVec w) : BitVec w := if x.ult y then y else x
def LLVM.smin (x y : BitVec w) : BitVec w := if x.slt y then x else y
def LLVM.smax (x y : BitVec w) : BitVec w := if x.slt y then y else x
def LLVM.uaddWithOverflow (x y : BitVec w) : BitVec w × Bool × Unit := (x + y, BitVec.uaddOverflow x y, ())
def LLVM.umulWithOverflow (x y : BitVec w) : BitVec w × Bool × Unit := (x * y, BitVec.umulOverflow x y, ())

mutual
def «quick_sort» (mem : Mem) (a11 : Ptr) (a12 : (BitVec 64)) (a13 : (BitVec 64)) : Option Mem :=
  b0 mem
partial_fixpoint
where
  b0 (mem : Mem) : Option Mem := do
    let v14 := (BitVec.sle a13 a12)
    if v14 then (b1 mem) else (b2 mem)
  partial_fixpoint
  b1 (mem : Mem) : Option Mem := do
    (b10 mem)
  partial_fixpoint
  b2 (mem : Mem) : Option Mem := do
    let v15 := (let base := a11; (base.1, base.2 + (4 : (BitVec 64)) * a13))
    let v16 := (Mem.load mem v15 32)
    (b3 mem a12 a12 v16)
  partial_fixpoint
  b3 (mem : Mem) (v17 : (BitVec 64)) (v18 : (BitVec 64)) (v16 : (BitVec 32)) : Option Mem := do
    let v19 := (BitVec.slt v18 a13)
    if v19 then (b5 mem v16 v17 v18) else (b4 mem v17)
  partial_fixpoint
  b4 (mem : Mem) (v17 : (BitVec 64)) : Option Mem := do
    (b9 mem v17)
  partial_fixpoint
  b5 (mem : Mem) (v16 : (BitVec 32)) (v17 : (BitVec 64)) (v18 : (BitVec 64)) : Option Mem := do
    let v20 := (let base := a11; (base.1, base.2 + (4 : (BitVec 64)) * v18))
    let v21 := (Mem.load mem v20 32)
    let v22 := (BitVec.slt v21 v16)
    if v22 then (b6 mem v16 v17 v18) else (b7 mem v17 v16 v18)
  partial_fixpoint
  b6 (mem : Mem) (v16 : (BitVec 32)) (v17 : (BitVec 64)) (v18 : (BitVec 64)) : Option Mem := do
    let v23 := (let base := a11; (base.1, base.2 + (4 : (BitVec 64)) * v17))
    let v24 := (Mem.load mem v23 32)
    let v25 := (let base := a11; (base.1, base.2 + (4 : (BitVec 64)) * v18))
    let v26 := (Mem.load mem v25 32)
    let v27 := (let base := a11; (base.1, base.2 + (4 : (BitVec 64)) * v17))
    let mem := (Mem.store mem v27 v26)
    let v28 := (let base := a11; (base.1, base.2 + (4 : (BitVec 64)) * v18))
    let mem := (Mem.store mem v28 v24)
    let v29 := (v17 + (1 : (BitVec 64)))
    (b7 mem v29 v16 v18)
  partial_fixpoint
  b7 (mem : Mem) (v30 : (BitVec 64)) (v16 : (BitVec 32)) (v18 : (BitVec 64)) : Option Mem := do
    (b8 mem v16 v18 v30)
  partial_fixpoint
  b8 (mem : Mem) (v16 : (BitVec 32)) (v18 : (BitVec 64)) (v30 : (BitVec 64)) : Option Mem := do
    let v31 := (v18 + (1 : (BitVec 64)))
    (b3 mem v30 v31 v16)
  partial_fixpoint
  b9 (mem : Mem) (v17 : (BitVec 64)) : Option Mem := do
    let v32 := (let base := a11; (base.1, base.2 + (4 : (BitVec 64)) * v17))
    let v33 := (Mem.load mem v32 32)
    let v34 := (let base := a11; (base.1, base.2 + (4 : (BitVec 64)) * a13))
    let v35 := (Mem.load mem v34 32)
    let v36 := (let base := a11; (base.1, base.2 + (4 : (BitVec 64)) * v17))
    let mem := (Mem.store mem v36 v35)
    let v37 := (let base := a11; (base.1, base.2 + (4 : (BitVec 64)) * a13))
    let mem := (Mem.store mem v37 v33)
    let v38 := (v17 - (1 : (BitVec 64)))
    let mem ← «quick_sort» mem a11 a12 v38
    let v39 := (v17 + (1 : (BitVec 64)))
    let mem ← «quick_sort» mem a11 v39 a13
    (b10 mem)
  partial_fixpoint
  b10 (mem : Mem) : Option Mem := do
    return mem
  partial_fixpoint
end
