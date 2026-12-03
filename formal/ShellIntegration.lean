import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

noncomputable section
open MeasureTheory Metric Set
open scoped RealInnerProductSpace
namespace CurvedKP

abbrev Ambient (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Radial integration by parts for one moving cut. Multiplication by a
compact radial test makes the integrals finite without restrictions on A. -/
theorem spherical_shell_by_parts {m : ℕ} (v : Ambient m)
    (g g' : ℝ → ℝ) (dg : ∀ s, HasDerivAt g (g' s) s) (cg' : Continuous g')
    (R : ℝ) (hR : 0 ≤ R) (cut : ∀ s, R^2 < s → g s = 0 ∧ g' s = 0)
    (A A' : Ambient m → ℝ) (cA : Continuous A) (cA' : Continuous A')
    (dA : ∀ x, HasLineDerivAt ℝ A (A' x) x v) :
    (∫ x, g' (‖x‖^2)*(2*inner x v)*A x) = -(∫ x, g (‖x‖^2)*A' x) := by
  have cg := continuous_iff_continuousAt.mpr (fun s => (dg s).continuousAt)
  have integr {f : Ambient m → ℝ} (hf : Continuous f)
      (hz : ∀ x, R^2 < ‖x‖^2 → f x = 0) : Integrable f := by
    apply hf.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Ambient m) R)
    intro x hx
    apply hz
    have h : R < ‖x‖ := by simpa [mem_closedBall,not_le] using hx
    exact (sq_lt_sq₀ hR (norm_nonneg x)).2 h
  let f := fun x : Ambient m => g (‖x‖^2)
  let f' := fun x : Ambient m => g' (‖x‖^2)*(2*inner x v)
  have df (x : Ambient m) : HasLineDerivAt ℝ f (f' x) x v := by
    have dx : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
    simpa [f,f',HasLineDerivAt,Function.comp_def] using ((dg _).comp 0 dx.norm_sq)
  have e := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ:=volume) (B:=ContinuousLinearMap.mul ℝ ℝ) (f:=f) (f':=f') (g:=A) (g':=A')
    (by
      change Integrable (fun x => g' (‖x‖^2)*(2*inner x v)*A x)
      apply integr
      · fun_prop
      · intro x hx; simp [(cut _ hx).2])
    (by
      change Integrable (fun x => g (‖x‖^2)*A' x)
      apply integr
      · fun_prop
      · intro x hx; simp [(cut _ hx).1])
    (by
      change Integrable (fun x => g (‖x‖^2)*A x)
      apply integr
      · fun_prop
      · intro x hx; simp [(cut _ hx).1])
    df dA
  change (∫ x, f x*A' x) = -(∫ x, f' x*A x) at e
  change (∫ x, f' x*A x) = -(∫ x, f x*A' x)
  linarith

/-- Directional derivative of the first cut factor times every surviving
cap weight. Tangency removes its second derivative term. -/
theorem tangent_cut_product {m : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p v : Ambient m) (n : ι → Ambient m) (tangent : inner p v = (0:ℝ))
    (a : ℝ) (b : ι → ℝ) (g g' : ℝ → ℝ) (dg : ∀ t, HasDerivAt g (g' t) t)
    (f f' : ι → ℝ → ℝ) (df : ∀ i t, HasDerivAt (f i) (f' i t) t) (x : Ambient m) :
    HasLineDerivAt ℝ
      (fun y => g (inner p y-a) * ∏ j ∈ s, f j (inner (n j) y-b j))
      (g (inner p x-a) * ∑ j ∈ s,
        (∏ l ∈ s.erase j, f l (inner (n l) x-b l)) *
        (f' j (inner (n j) x-b j)*inner (n j) v)) x v := by
  have dlin (q : Ambient m) (b₀ : ℝ) :
      HasDerivAt (fun t : ℝ => inner q (x+t • v)-b₀) (inner q v) 0 := by
    simpa only [inner_add_right,real_inner_smul_right, id_eq, one_mul] using
      ((((hasDerivAt_id' (0:ℝ)).mul_const (inner q v)).const_add (inner q x)).sub_const b₀)
  have dprod := HasDerivAt.finset_prod (u:=s) (f:=fun j t => f j (inner (n j) (x+t • v)-b j))
    (fun j _ => (df j _).comp 0 (dlin (n j) (b j)))
  simpa only [HasLineDerivAt,Function.comp_apply,zero_smul,add_zero,tangent,mul_zero,zero_mul,zero_add,smul_eq_mul] using
    (((dg _).comp 0 (dlin p a)).mul dprod)

#print axioms spherical_shell_by_parts
#print axioms tangent_cut_product
end CurvedKP
