import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

noncomputable section
open Set
namespace CurvedKP

private def lin (a b t : ℝ) := (1-t)*a+t*b
private theorem dlin (a b t : ℝ) : HasDerivAt (lin a b) (b-a) t := by
  convert ((((hasDerivAt_id' t).const_sub 1).mul_const a).add ((hasDerivAt_id' t).mul_const b)) using 1; ring

/-- The nonlinear hyperbolic lift interpolates the spatial Grams and the squared
time coordinates. A single endpoint slack test guarantees monotonicity of
its actual pairwise hyperbolic cosine throughout the interval. -/
theorem nonlinear_lift_pair_monotone (a b c d P Q : ℝ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (slack : (b*d/2)*(a/b-c/d)^2 ≤ Q-P) :
    MonotoneOn (fun t => Real.sqrt ((1-t)*a^2+t*b^2) * Real.sqrt ((1-t)*c^2+t*d^2) -
      ((1-t)*(a*c-P)+t*(b*d-Q))) (Icc (0:ℝ) 1) := by
  let X := lin (a^2) (b^2)
  let Y := lin (c^2) (d^2)
  let U := b^2-a^2
  let V := d^2-c^2
  let Z := fun t => Real.sqrt (X t*Y t)
  let L := lin (a*c-P) (b*d-Q)
  let slope := fun t => (U*Y t+X t*V)/(2*Z t)
  have pos (a b : ℝ) (h₁ : 0<a) (h₂ : 0<b) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0<lin a b t := by
    unfold lin
    by_cases hz : t=0
    · simp [hz,h₁]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) h₁.le) (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm hz)) h₂)
  have xp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < X t := pos _ _ (sq_pos_of_pos ha) (sq_pos_of_pos hb) _ ht
  have yp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < Y t := pos _ _ (sq_pos_of_pos hc) (sq_pos_of_pos hd) _ ht
  have zp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < Z t := Real.sqrt_pos.mpr (mul_pos (xp _ ht) (yp _ ht))
  have dx (t : ℝ) : HasDerivAt X U t := dlin _ _ _
  have dy (t : ℝ) : HasDerivAt Y V t := dlin _ _ _
  have dz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt Z (slope t) t := by
    exact (((dx t).mul (dy t)).sqrt (mul_pos (xp _ ht) (yp _ ht)).ne')
  have ds (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt slope (-(U*Y t-X t*V)^2/(4*(Z t)^3)) t := by
    have den : (2:ℝ)*Z t ≠ 0 := ne_of_gt (mul_pos (by norm_num) (zp _ ht))
    have square : (Z t)^2 = X t*Y t := Real.sq_sqrt (mul_pos (xp _ ht) (yp _ ht)).le
    have deriv := (((dy t).const_mul U).add ((dx t).mul_const V)).div ((dz t ht).const_mul 2) den
    convert deriv using 1
    dsimp only [slope]
    field_simp [(zp _ ht).ne']
    linear_combination -32 * U * V * (Z t)^3 * square
  have anti : AntitoneOn slope (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (ds t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (ds t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(ds t (interior_subset ht)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by have := zp t (interior_subset ht); positivity)
  have endsl : b*d-Q-(a*c-P) ≤ slope 1 := by
    dsimp [slope,U,V,X,Y,Z,lin]
    simp only [sub_self,zero_mul,zero_add,one_mul]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb.le,Real.sqrt_sq hd.le]
    have ident : ((b^2-a^2)*d^2+b^2*(d^2-c^2))/(2*(b*d)) - (b*d-Q-(a*c-P)) =
        (Q-P)-(b*d/2)*(a/b-c/d)^2 := by field_simp [hb.ne',hd.ne']; ring
    linarith only [slack,ident]
  have mon : MonotoneOn (fun t => Z t-L t) (Icc (0:ℝ) 1) := by
    have deriv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := (dz t ht).sub (dlin (a*c-P) (b*d-Q) t)
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(deriv t (interior_subset ht)).deriv]
      exact sub_nonneg.mpr (endsl.trans (anti (interior_subset ht) (by simp) (interior_subset ht).2))
  intro s hs t ht hst
  have le := mon hs ht hst
  change Real.sqrt (X s*Y s)-L s ≤ Real.sqrt (X t*Y t)-L t at le
  rw [Real.sqrt_mul (xp s hs).le,Real.sqrt_mul (xp t ht).le] at le
  exact le

#print axioms nonlinear_lift_pair_monotone
end CurvedKP
