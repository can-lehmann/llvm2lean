import QuickSort.Generated

def Mem.view (mem : Mem) (a : Ptr) : Int → Int :=
  fun k => if 0 ≤ k ∧ k < 2 ^ 62 then (mem.load (a.1, a.2 + 4 * BitVec.ofInt 64 k) 32).toInt else 0

def Small (x : BitVec 64) : Prop := 0 ≤ x.toInt ∧ x.toInt < 2 ^ 62

theorem Small.toNat {x : BitVec 64} (h : Small x) : x.toNat < 2 ^ 62 ∧ x.toInt = x.toNat := by
  simp only [Small, BitVec.toInt_eq_toNat_cond] at *
  split at * <;> omega

theorem Mem.load_view (mem : Mem) (a : Ptr) (x : BitVec 64) (hx : Small x) :
    (mem.load (a.1, a.2 + 4 * x) 32).toInt = mem.view a x.toInt := by
  simp only [Mem.view, ite_eq_left (And.intro hx.1 hx.2), BitVec.ofInt_toInt]

theorem Mem.view_store (mem : Mem) (a : Ptr) (x : BitVec 64) (v : BitVec 32)
    (h : (mem.regions a.1).isRight) (hx : Small x) :
    (mem.store (a.1, a.2 + 4 * x) v).view a = fun k => if k = x.toInt then v.toInt else mem.view a k := by
  funext k
  obtain ⟨hx₁, hx₂⟩ := hx.toNat
  by_cases hk : k = x.toInt
  · subst hk
    simp only [Mem.view, ite_eq_left (And.intro hx.1 hx.2), BitVec.ofInt_toInt]
    simp [h]
  · simp only [Mem.view, hk, ite_false]
    split
    · rw [Mem.load_store_index_ne _ _ 4 _ x _ 32 (by decide) (by decide) ?_ ?_ (by simp; omega)]
      · intro e
        apply hk
        have := congrArg BitVec.toNat e
        simp [BitVec.toNat_ofInt] at this
        omega
      · simp [BitVec.toNat_ofInt]
        omega
    · rfl

def Frame (a : Ptr) (mem mem' : Mem) : Prop :=
  (∀ id, id ≠ a.1 → mem'.regions id = mem.regions id) ∧ mem'.next = mem.next ∧ (mem'.regions a.1).isRight

theorem Frame.refl {a : Ptr} {mem : Mem} (h : (mem.regions a.1).isRight) : Frame a mem mem :=
  ⟨fun _ _ => rfl, rfl, h⟩

theorem Frame.trans {a : Ptr} {m₁ m₂ m₃ : Mem} (h₁ : Frame a m₁ m₂) (h₂ : Frame a m₂ m₃) : Frame a m₁ m₃ :=
  ⟨fun id h => (h₂.1 id h).trans (h₁.1 id h), h₂.2.1.trans h₁.2.1, h₂.2.2⟩

theorem Frame.store {a : Ptr} {mem : Mem} (x : BitVec 64) (v : BitVec 32) (h : (mem.regions a.1).isRight) :
    Frame a mem (mem.store (a.1, a.2 + 4 * x) v) :=
  ⟨fun id hid => Mem.regions_store_ne mem _ v id hid, rfl, Mem.isRight_regions_store mem _ v _ h⟩
