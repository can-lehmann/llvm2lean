import QuickSort.Correct

theorem toInt_lt_32 (x : BitVec 32) : x.toInt < 2 ^ 31 := by
  simpa using BitVec.toInt_lt (x := x)

theorem toInt_succ_32 (i : BitVec 32) (h : i.toInt + 1 < 2 ^ 31) : (i + 1).toInt = i.toInt + 1 := by
  have : -2 ^ 31 ≤ i.toInt := by simpa using BitVec.le_toInt i
  rw [BitVec.toInt_add_of_not_saddOverflow (by simp [BitVec.saddOverflow]; omega)]
  simp

theorem toInt_signExtend_32 (x : BitVec 32) : (BitVec.signExtend 64 x).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le (by omega)

theorem fill_loop (n : BitVec 32) (a : Ptr) (k : Nat) :
    ∀ (mem : Mem) (i : BitVec 32), (n.toInt - i.toInt).toNat = k → i.toInt ≤ n.toInt →
      (mem.regions a.1).isRight →
      ∃ mem', quick_sort_spec.b41 mem i n a = quick_sort_spec.b45 mem' n a ∧ (mem'.regions a.1).isRight := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro mem i hk hi hr
  rw [quick_sort_spec.b41.eq_1]
  by_cases hlt : i.toInt < n.toInt
  · have hs : i.slt n = true := BitVec.slt_iff_toInt_lt.mpr hlt
    have hi1 := toInt_succ_32 i (by have := toInt_lt_32 n; omega)
    simp only [hs, ite_true, quick_sort_spec.b43.eq_1, quick_sort_spec.b44.eq_1, Mem.any]
    exact ih _ (by omega) _ (i + 1) rfl (by omega) (Mem.isRight_regions_store _ _ _ _ hr)
  · have hs : ¬ i.slt n = true := by rw [BitVec.slt_iff_toInt_lt]; exact hlt
    simp only [hs, Bool.false_eq_true, ite_false, quick_sort_spec.b42.eq_1]
    exact ⟨mem, rfl, hr⟩

theorem toInt_pred_32 (n : BitVec 32) (h : 0 ≤ n.toInt) : (n - 1).toInt = n.toInt - 1 := by
  have := toInt_lt_32 n
  rw [BitVec.toInt_sub_of_not_ssubOverflow (by simp [BitVec.ssubOverflow]; omega)]
  simp

theorem Small.signExtend_32 (x : BitVec 32) (h : 0 ≤ x.toInt) : Small (BitVec.signExtend 64 x) := by
  have := toInt_lt_32 x
  exact ⟨by rw [toInt_signExtend_32]; exact h, by rw [toInt_signExtend_32]; omega⟩

theorem check_loop (n : BitVec 32) (a : Ptr) (k : Nat) :
    ∀ (mem : Mem) (i : BitVec 32), Spec.Sorted (mem.view a) 0 (n.toInt - 1) →
      (n.toInt - i.toInt).toNat = k → 0 ≤ i.toInt → i.toInt + 1 < 2 ^ 31 →
      quick_sort_spec.b46 mem i n a = quick_sort_spec.b50 mem a := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro mem i hs hk h₀ h₁
  have hi1 := toInt_succ_32 i h₁
  rw [quick_sort_spec.b46.eq_1]
  by_cases hlt : (i + 1).toInt < n.toInt
  · have hc : (i + 1).slt n = true := BitVec.slt_iff_toInt_lt.mpr hlt
    have hle : (mem.load (a.1, a.2 + 4 * BitVec.signExtend 64 i) 32).sle
        (mem.load (a.1, a.2 + 4 * BitVec.signExtend 64 (i + 1)) 32) = true := by
      rw [BitVec.sle_iff_toInt_le, Mem.load_view _ a _ (Small.signExtend_32 i h₀),
        Mem.load_view _ a _ (Small.signExtend_32 (i + 1) (by omega)), toInt_signExtend_32, toInt_signExtend_32]
      exact hs _ _ (by omega) (by omega) (by omega)
    rw [← ih _ (by omega) mem (i + 1) hs rfl (by omega) (by have := toInt_lt_32 n; omega)]
    simp only [hc, ↓reduceIte, quick_sort_spec.b48.eq_def, hle, quick_sort_spec.b49.eq_1]
  · have hc : ¬ (i + 1).slt n = true := by rw [BitVec.slt_iff_toInt_lt]; exact hlt
    simp only [hc, Bool.false_eq_true, ite_false, quick_sort_spec.b47.eq_1]

theorem quick_sort_spec_rest (mem : Mem) (n : BitVec 32) (a : Ptr) (hr : (mem.regions a.1).isRight)
    (hn : 0 ≤ n.toInt) : ∃ mem', quick_sort_spec.b41 mem 0 n a = pure mem' := by
  obtain ⟨mem₁, e₁, hr₁⟩ := fill_loop n a _ mem 0 rfl (by simpa using hn) hr
  have hpred := toInt_pred_32 n hn
  have := toInt_lt_32 n
  obtain ⟨mem₂, e₂, -, s₂, -⟩ := quick_sort_correct mem₁ a 0 (BitVec.signExtend 64 (n - 1)) (by simp)
    (by rw [toInt_signExtend_32]; omega) hr₁
  rw [toInt_signExtend_32, hpred] at s₂
  rw [e₁, quick_sort_spec.b45.eq_1]
  simp only [e₂, pure_bind]
  rw [check_loop n a _ mem₂ 0 (by simpa using s₂) rfl (by simp) (by simp), quick_sort_spec.b50.eq_1]
  exact ⟨_, rfl⟩

theorem correct_of_pure {x : LLVM.M α} {m : α} (h : x = pure m) :
    match x.run with
    | some (.ok _) => True
    | some (.error .assumption) => True
    | _ => False := by
  rw [h]
  trivial

theorem quick_sort_spec_correct : LLVM.Correct quick_sort_spec := by
  intro mem
  rw [quick_sort_spec.eq_1, quick_sort_spec.b40.eq_1]
  simp only [Mem.any, Mem.malloc]
  by_cases h₀ : 0 ≤ (BitVec.ofNat 32 (mem.input mem.inputPos)).toInt
  · have hs : (0 : BitVec 32).sle (BitVec.ofNat 32 (mem.input mem.inputPos)) = true := by
      rw [BitVec.sle_iff_toInt_le]; simpa using h₀
    simp only [hs, ↓reduceIte]
    exact correct_of_pure (quick_sort_spec_rest _ _ (mem.next, 0) (by simp) h₀).choose_spec
  · have hs : ¬ (0 : BitVec 32).sle (BitVec.ofNat 32 (mem.input mem.inputPos)) = true := by
      rw [BitVec.sle_iff_toInt_le]; simpa using h₀
    simp only [hs]
    trivial
