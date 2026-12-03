import CapLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace CurvedKP

def shellBump (w s : ℝ) := expNegInvGlue (w^2-(s-1)^2)

private theorem glue_derivative (u : ℝ) :
    HasDerivAt expNegInvGlue (u⁻¹^2*expNegInvGlue u) u := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 u

private theorem bump_derivative (w x : ℝ) :
    HasDerivAt (shellBump w)
      (((w^2-(x-1)^2)⁻¹^2*shellBump w x)*(-2*(x-1))) x := by
  have du : HasDerivAt (fun t : ℝ => w^2-(t-1)^2) (-2*(x-1)) x := by
    convert ((((hasDerivAt_id' x).sub_const 1).pow 2).const_sub (w^2)) using 1
    simp
  exact (glue_derivative _).comp x du

theorem shellBump_outside {w : ℝ} (hw : 0 ≤ w) {s : ℝ} (ho : s ≤ 1-w ∨ 1+w ≤ s) :
    shellBump w s=0 := by
  have bound : w ≤ |s-1| := by rw [le_abs]; rcases ho with lo|hi <;> first | left; linarith | right; linarith
  apply expNegInvGlue.zero_of_nonpos
  have := (sq_le_sq₀ hw (abs_nonneg _)).2 bound
  rw [sq_abs] at this; linarith

theorem shellBump_test {w : ℝ} (hw : 0<w) (hs : w<1) :
    let η := shellBump w
    let g := deriv η
    let g₁ := deriv g
    (∀ s, HasDerivAt η (g s) s) ∧ (∀ s, HasDerivAt g (g₁ s) s) ∧ Continuous g₁ ∧
    (∀ s, (2:ℝ)^2 ≤ s → η s=0 ∧ g s=0 ∧ g₁ s=0) ∧
    (∫ t in (1-w)..(1+w), -g t = 0) ∧ (∀ t, t ≤ 1 → -g t ≤ 0) ∧
    (∀ t, 1 ≤ t → 0 ≤ -g t) ∧ (∀ t, t ∉ Ioc (1-w) (1+w) → -g t=0) ∧
    (∀ t, 0 ≤ η t) ∧ 0 < η 1 := by
  let η := shellBump w
  let g := deriv η
  let g₁ := deriv g
  have sm : ContDiff ℝ 2 η := expNegInvGlue.contDiff.comp (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2))
  have sm₁ : ContDiff ℝ 1 g := (contDiff_succ_iff_deriv.mp sm).2.2
  have dη (s : ℝ) : HasDerivAt η (g s) s := ((sm.differentiable (by norm_num)) s).hasDerivAt
  have dg (s : ℝ) : HasDerivAt g (g₁ s) s := ((sm₁.differentiable le_rfl) s).hasDerivAt
  have der (s : ℝ) : g s = (((w^2-(s-1)^2)⁻¹^2*η s)*(-2*(s-1))) := (bump_derivative w s).deriv
  have pos (s : ℝ) : 0 ≤ η s := expNegInvGlue.nonneg _
  have outside (s : ℝ) (ho : s ≤ 1-w ∨ 1+w ≤ s) : η s=0 := shellBump_outside hw.le ho
  have gone (s : ℝ) (ho : s ≤ 1-w ∨ 1+w ≤ s) : g s=0 := by rw [der,outside s ho]; ring
  refine ⟨dη,dg,sm₁.continuous_deriv le_rfl,?_,?_,?_,?_,?_,pos,?_⟩
  · intro s h
    have bound : 1+w<s := by nlinarith
    have ev : g =ᶠ[𝓝 s] (fun _ => 0) := by
      filter_upwards [Ioi_mem_nhds bound] with x hx
      exact gone x (Or.inr (le_of_lt hx))
    exact ⟨outside _ (Or.inr bound.le),gone _ (Or.inr bound.le),ev.deriv_eq.trans (deriv_const ..)⟩
  · rw [intervalIntegral.integral_neg,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => dη s) (sm₁.continuous.intervalIntegrable _ _),outside _ (Or.inr le_rfl),outside _ (Or.inl le_rfl)]
    ring
  · intro t ht
    change -g t ≤ 0
    rw [der]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (sq_nonneg _) (pos _)) (by linarith))
  · intro t ht
    change 0 ≤ -g t
    rw [der]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (pos _)) (by linarith))
  · intro t ht
    have ho : t≤1-w ∨ 1+w≤t := by by_contra! h; exact ht ⟨h.1,h.2.le⟩
    change -g t=0
    simp [gone t ho]
  · apply expNegInvGlue.pos_of_pos; nlinarith [sq_pos_of_pos hw]

#print axioms shellBump_outside
#print axioms shellBump_test
end CurvedKP
