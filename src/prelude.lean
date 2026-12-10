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

theorem Mem.load_congr {mem mem' : Mem} {ptr : Ptr} {w : Nat}
    (h : ∀ i < (w + 7) / 8, mem.cell (ptr.1, ptr.2 + BitVec.ofNat 64 i) = mem'.cell (ptr.1, ptr.2 + BitVec.ofNat 64 i)) :
    mem.load ptr w = mem'.load ptr w := by
  unfold Mem.load
  congr 1
  replace h : ∀ i ∈ List.range ((w + 7) / 8), _ := fun i hi => h i (List.mem_range.mp hi)
  generalize List.range ((w + 7) / 8) = l at h
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

theorem Mem.load_write_of_disjoint (mem : Mem) (ptr target : Ptr) (size : Nat) (cell : Nat → BitVec 8 ⊕ Ptr) (w : Nat)
    (h : ∀ i < (w + 7) / 8, target.1 = ptr.1 → size ≤ (target.2 + BitVec.ofNat 64 i - ptr.2).toNat) :
    (mem.write ptr size cell).load target w = mem.load target w := by
  apply Mem.load_congr
  intro i hi
  rw [Mem.cell_write]
  split
  · next hc => exact absurd hc.2.2 (Nat.not_lt.mpr (h i hi hc.1))
  · rfl

theorem Mem.foldr_bytes (f : Nat → Nat) (l : List Nat) (acc : Nat) :
    l.foldr (fun i acc => f i + acc * 256) acc = l.foldr (fun i acc => f i + acc * 256) 0 + acc * 256 ^ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldr_cons, List.length_cons, ih, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc]
    omega

theorem Mem.foldr_range_bytes (f : Nat → Nat) (y n : Nat) (h : ∀ i < n, f i = y / 256 ^ i % 256) :
    (List.range n).foldr (fun i acc => f i + acc * 256) 0 = y % 256 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, Mem.foldr_bytes,
      ih (fun i hi => h i (by omega)), h n (by omega), List.length_range, Nat.pow_succ, Nat.mod_mul]
    simp [Nat.mul_comm]

theorem Mem.load_of_cells (mem : Mem) (ptr : Ptr) (w y : Nat)
    (h : ∀ i < (w + 7) / 8, mem.cell (ptr.1, ptr.2 + BitVec.ofNat 64 i) = Sum.inl (BitVec.ofNat 8 (y / 256 ^ i))) :
    mem.load ptr w = BitVec.ofNat w y := by
  unfold Mem.load
  rw [Mem.foldr_range_bytes _ y _ (fun i hi => by simp [h i hi])]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  apply Nat.mod_mod_of_dvd
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  exact Nat.pow_dvd_pow 2 (by omega)

theorem Mem.load_store (mem : Mem) (ptr : Ptr) (value : BitVec w) (w' : Nat)
    (halloc : (mem.regions ptr.1).isRight) (hw : (w' + 7) / 8 ≤ (w + 7) / 8) (hsize : (w' + 7) / 8 ≤ 2 ^ 64) :
    (mem.store ptr value).load ptr w' = value.setWidth w' := by
  rw [Mem.load_of_cells _ _ _ value.toNat]
  · apply BitVec.eq_of_toNat_eq
    simp
  · intro i hi
    have hi' : i < 2 ^ 64 := by omega
    unfold Mem.store
    rw [Mem.cell_write, show ptr.2 + BitVec.ofNat 64 i - ptr.2 = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi', ite_eq_left ⟨rfl, halloc, by omega⟩]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

def LLVM.ctpop (x : BitVec w) : BitVec w :=
  BitVec.ofNat w ((List.range w).countP (fun i => x.getLsbD i))

def LLVM.umin (x y : BitVec w) : BitVec w := if x.ult y then x else y
def LLVM.umax (x y : BitVec w) : BitVec w := if x.ult y then y else x
def LLVM.smin (x y : BitVec w) : BitVec w := if x.slt y then x else y
def LLVM.smax (x y : BitVec w) : BitVec w := if x.slt y then y else x
def LLVM.uaddWithOverflow (x y : BitVec w) : BitVec w × Bool × Unit := (x + y, BitVec.uaddOverflow x y, ())
def LLVM.umulWithOverflow (x y : BitVec w) : BitVec w × Bool × Unit := (x * y, BitVec.umulOverflow x y, ())

