module
public import C95.Main
@[expose] public section

/- Local model check. The only mathematical input is the candidate bound.
   Icc l r is the interval l, ..., r, inclusive. The two index maps
   below are explicit, including at the two endpoint cuts. -/
open Finset

theorem one_based_95a (m : ℕ) (_hm : 1 ≤ m) (u v : ℕ → ℝ)
    (h : ∀ i ∈ Icc 1 m, 0 ≤ u i ∧ 0 ≤ v i ∧ u i + v i ≤ 1) :
    ∃ z : ℕ → ℝ, (∀ i ∈ Icc 1 m, z i = v i ∨ z i = -u i) ∧
      ∀ k ∈ Icc 0 m,
        |(∑ i ∈ Icc 1 k, z i) - (∑ i ∈ Icc (k + 1) m, z i)| ≤ (249 : ℝ) / 200 := by
  have input (i : Fin m) := h (i.val + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
  obtain ⟨w, hw, bound⟩ := C95.ring_loading_249_200 m
    (fun i => u (i.val + 1)) (fun i => v (i.val + 1))
    (fun i => (input i).1) (fun i => (input i).2.1) (fun i => (input i).2.2)
  let z : ℕ → ℝ := fun i => if t : i - 1 < m then w ⟨i - 1, t⟩ else 0
  have shift (i : Fin m) : z (i.val + 1) = w i := by simp [z, i.isLt]
  refine ⟨z, ?_, ?_⟩
  · intro i hi
    obtain ⟨low, high⟩ := mem_Icc.mp hi
    let j : Fin m := ⟨i - 1, by omega⟩
    have back : j.val + 1 = i := by dsimp [j]; omega
    have choice : z (j.val + 1) = v (j.val + 1) ∨ z (j.val + 1) = -u (j.val + 1) := by
      rw [shift]
      exact hw j
    rwa [back] at choice
  · intro k hk
    obtain ⟨_,high⟩ := mem_Icc.mp hk
    have left : (∑ i : Fin m with i.val < k, w i) = ∑ i ∈ Icc 1 k, z i := by
      apply sum_bij (fun i _ => i.val + 1)
      · intro i hi
        have := (mem_filter.mp hi).2
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ heq
        exact Fin.ext (Nat.succ.inj heq)
      · intro i hi
        obtain ⟨l,r⟩ := mem_Icc.mp hi
        refine ⟨⟨i - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;> dsimp <;> omega
      · exact fun i _ => (shift i).symm
    have right : (∑ i : Fin m with k ≤ i.val, w i) = ∑ i ∈ Icc (k + 1) m, z i := by
      apply sum_bij (fun i _ => i.val + 1)
      · intro i hi
        have := (mem_filter.mp hi).2
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ heq
        exact Fin.ext (Nat.succ.inj heq)
      · intro i hi
        obtain ⟨l,r⟩ := mem_Icc.mp hi
        refine ⟨⟨i - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;> dsimp <;> omega
      · exact fun i _ => (shift i).symm
    rw [← left, ← right]
    exact bound ⟨k,by omega⟩

#check one_based_95a
#print axioms one_based_95a
