import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Integration of the cylindrical Jacobian times the length of a vertical ball chord. -/
noncomputable section
open MeasureTheory Set Real
namespace WedgeRadial

theorem integral_chord {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    (∫ r in sqrt t..sqrt s, 2*r*sqrt (s-r^2)) = (2/3:ℝ)*(s-t)^(3/2:ℝ) := by
  have hs : 0 ≤ s := ht.trans hts
  have hderiv (r : ℝ) (hr : r ∈ uIcc (sqrt t) (sqrt s)) :
      HasDerivAt (fun r : ℝ => -(2/3:ℝ)*(s-r^2)^(3/2:ℝ)) (2*r*sqrt (s-r^2)) r := by
    rw [uIcc_of_le (sqrt_le_sqrt hts)] at hr
    have h := ((hasDerivAt_const r s).sub ((hasDerivAt_id r).pow 2)).rpow_const
      (p:=3/2) (.inr (by norm_num))
    convert h.const_mul (-(2/3:ℝ)) using 1
    simp only [id_eq,show (3/2:ℝ)-1=1/2 by norm_num, ← sqrt_eq_rpow]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((show Continuous (fun r : ℝ => 2*r*sqrt (s-r^2)) by fun_prop).intervalIntegrable ..)
  simpa [sq_sqrt ht, sq_sqrt hs, Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)] using h

#print axioms integral_chord
end WedgeRadial
