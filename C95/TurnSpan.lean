/-
The modular calculations are
adapted from Jing Qian, C95 (2026), revision 0e56915, sections 3 and 6.
MIT license, reproduced in LICENSE.
The endpoint transfer combines the strong span with the real lifts.
-/
module

public import C95.Sec3_4_Lift

/-! A large increment on either full-mesh lift fixes the orientation
of both lifts. This proof works for every pair of mesh points. -/
@[expose] public section
noncomputable section

namespace C95
namespace TwoRefContext
namespace RowMark
variable {C : TwoRefContext} (R : C.RowMark) {s t : ℝ}

theorem strong_full : ∃ b : Bool, Qval - 12 ≤ R.markSign * R.inc b 2 (Qval - 2) := by
  obtain ⟨b, hb⟩ := R.strong_span .left .right (by norm_num [Qval, Tval])
  have hm := R.outer_margin b
  refine ⟨b, ?_⟩
  rcases R.sign_cases with h | h
  · rw [h, one_mul] at hm ⊢
    rcases lt_abs.mp hb with v|v <;>linarith
  · rw [h, neg_one_mul] at hm ⊢
    rcases lt_abs.mp hb with v|v <;>linarith

theorem strong_rise (hs : Half s) (ht : Half t) (hd : Qval - 4 ≤ t-s)
    (hpos : R.markSign = 1) :
    (R.F s < R.F t ∨ (R.F t-R.F s = R.x t-R.x s ∧ -4 ≤ R.F t-R.F s)) ∧
    (R.G s < R.G t ∨ (R.G t-R.G s = R.x (t-Qval)-R.x (s-Qval) ∧ -4 ≤ R.G t-R.G s)) := by
  have a : s=2 := by linarith [ht.1,hs.1]
  have b : t=Qval-2 := by linarith [ht.1,hs.1]
  subst s t
  constructor
  · rcases R.outer_alternative true with h|h
    · rw [hpos,one_mul] at h
      change R.gutter ≤ R.F (Qval-2)-R.F 2 at h
      left;linarith [R.gutter_pos]
    exact .inr ⟨h.2.2.2.2.1.symm,h.2.1⟩
  rcases R.outer_alternative false with h|h
  · rw [hpos,one_mul] at h
    change R.gutter ≤ R.G (Qval-2)-R.G 2 at h
    left;linarith [R.gutter_pos]
  exact .inr ⟨h.2.2.2.2.1.symm,h.2.1⟩

private theorem turn_cross_arith {σ d f g F G : ℝ}
    (he : σ = 1 ∨ σ = -1)
    (h₀ : |f-g| ≤ d/2+8) (h₁ : |F-G| ≤ d/2+8)
    (h₂ : |f-G| ≤ 46+3*(d/2+4)) (h₃ : |F-g| ≤ 46+3*(d/2+4))
    (hb : 38 ≤ σ*(F-f) ∨ 38 ≤ σ*(G-g)) :
    |f-G+σ*(100+d)/2| ≤ d+20 ∧ |g-F+σ*(100+d)/2| ≤ d+20 ∧
    (σ = -1 → f-G+σ*(100+d)/2 ≤ d+8 ∧ g-F+σ*(100+d)/2 ≤ d+8) := by
  rw [abs_le] at h₀ h₁ h₂ h₃
  rcases he with rfl | rfl <;> rcases hb with hb | hb <;>
    simp only [one_mul, neg_one_mul, abs_le] at hb ⊢ <;>
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> first | linarith | (intro e; constructor <;> linarith)

/-- Strong lower and coarse upper bounds for both cross increments
on the full interval, paired with the signed half period. -/
private theorem turn_cross_bounds :
    |R.F 2 - R.G (Qval-2) + R.markSign * W R.row / 2| ≤ k R.row + 20 ∧
    |R.G 2 - R.F (Qval-2) + R.markSign * W R.row / 2| ≤ k R.row + 20 ∧
    (R.markSign = -1 → R.F 2 - R.G (Qval-2) + R.markSign * W R.row / 2 ≤ k R.row + 8 ∧
      R.G 2 - R.F (Qval-2) + R.markSign * W R.row / 2 ≤ k R.row + 8) := by
  obtain ⟨b, hb⟩ := R.strong_full
  refine turn_cross_arith R.sign_cases (R.paired (.full .left))
    (R.paired (.full .right)) ?_ ?_ ?_
  · have h₁ := R.F_anchor Half.left
    have h₂ := R.G_anchor Half.right
    have h₃ := R.F_anchor (show Half 26 from ⟨by norm_num [Qval],by simpa using OnMesh.int 26⟩)
    have g := abs_sub_le (R.F 2) (R.G 24) (R.G (Qval-2))
    have r := abs_sub_le (R.G 24) (R.F 26) (R.G (Qval-2))
    rw [abs_sub_comm (R.G 24) (R.F 26),abs_sub_comm (R.F 26) (R.G (Qval-2))] at r
    norm_num [Qval] at h₁ h₂ h₃ g r ⊢
    linarith
  · have h₁ := R.pivot2 Half.right Half.mid (by norm_num [Qval]) (by norm_num [Qval])
    have h₂ := R.pivot2 Half.mid Half.left (by norm_num [Qval]) (by norm_num [Qval])
    have h₃ := R.pivot4 Half.mid Half.mid (by norm_num [Qval]) (by norm_num [Qval]) (by norm_num [Qval])
    have g := abs_sub_le (R.F (Qval-2)) (R.G (Qval/2)) (R.G 2)
    have r := abs_sub_le (R.G (Qval/2)) (R.F (Qval/2)) (R.G 2)
    rw [abs_sub_comm (R.G (Qval/2)) (R.F (Qval/2))] at r
    norm_num [Qval] at h₁ h₂ h₃ g r ⊢
    linarith
  · rw [show Qval - 12 = 38 by norm_num [Qval]] at hb
    cases b
    · exact Or.inr hb
    · exact Or.inl hb

theorem jump_zero : |R.V 2 - R.V (-2)| ≤ k R.row + 20 := by
  rw [show (-2 : ℝ) = Qval - 2 - Qval by ring, R.V_pos .left, R.V_neg .right,
    sub_sub_eq_add_sub, add_sub_right_comm]
  exact R.turn_cross_bounds.1

theorem jump_wrap : |R.V (-48) + R.markSign * W R.row - R.V 48| ≤ k R.row + 20 := by
  rw [show (-48 : ℝ) = 2 - Qval by norm_num [Qval],
    show (48 : ℝ) = Qval - 2 by norm_num [Qval], R.V_neg .left, R.V_pos .right]
  convert R.turn_cross_bounds.2.1 using 2
  ring

theorem jump_upper (hs : R.markSign = -1) :
    R.V 2 - R.V (-2) ≤ k R.row + 8 ∧
    R.V (-48) + R.markSign * W R.row - R.V 48 ≤ k R.row + 8 := by
  have h := R.turn_cross_bounds.2.2 hs
  constructor
  · rw [show (-2 : ℝ) = Qval - 2 - Qval by ring, R.V_pos .left, R.V_neg .right,
      sub_sub_eq_add_sub, add_sub_right_comm]
    exact h.1
  rw [show (-48 : ℝ) = 2 - Qval by norm_num [Qval],
    show (48 : ℝ) = Qval - 2 by norm_num [Qval], R.V_neg .left, R.V_pos .right]
  linarith [h.2]

end RowMark
end TwoRefContext
end C95
