import WallTheorem
import RegularizedGram
import SecondVariationComparison
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Set Matrix MeasureTheory
open scoped RealInnerProductSpace

namespace CurvedKP

/-- C¹ square factor for a regularized spherical Gram path. The columns
have common squared length 1+ε, so the same normalization works at all times. -/
theorem spherical_gram_path {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (da : ∀ i, A i i = 1) (db : ∀ i, B i i = 1)
    (order : ∀ i j, B i j ≤ A i j) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, ContDiffOn ℝ 1 (fun t => R t i j) (Icc 0 1)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, (R t).transpose * R t = RegularizedGram.pencil A B ε t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ i, ((R t).transpose * R t) i i = 1+ε) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t →
        ∀ i j, ((R t).transpose * R t) i j ≤ ((R s).transpose * R s) i j) := by
  obtain ⟨R, hc, hg⟩ := RegularizedGram.cholesky n (RegularizedGram.pencil A B ε)
    (Icc 0 1) (by
      intro i j
      change ContDiffOn ℝ 1 (fun t : ℝ => (1-t)*A i j + t*B i j + Matrix.diagonal (fun _ : Fin n => ε) i j) _
      fun_prop)
    (fun _ ht => RegularizedGram.pencil_pos hA hB he ht)
  refine ⟨R,hc,hg,?_,?_⟩
  · intro t ht i
    rw [hg t ht]
    simp [RegularizedGram.pencil, da, db]
  · intro s hs t ht hst i j
    rw [hg s hs,hg t ht]
    change (1-t)*A i j+t*B i j+_ ≤ (1-s)*A i j+s*B i j+_
    nlinarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr (order i j))]

/-- For two cuts, the right derivative of the flat sublevel volume is monotone.
The formula is also used on an affine ridge with more remaining dimensions. -/
def flatVolume {m k : ℕ} (n : Fin k → WallSlicing.E m) (b : Fin k → ℝ) (s : ℝ) : ℝ :=
  volume.real {x : WallSlicing.E m | dist x 0 ^ 2 ≤ s ∧ ∀ i, b i ≤ inner (n i) x}

def density (w : ℝ → ℝ) (x : ℝ) := derivWithin w (Ioi x) x

theorem ridge_density_mono {m k : ℕ} (hm : 3 ≤ m) (hk : k < m)
    (n : Fin k → WallSlicing.E m) (b : Fin k → ℝ) :
    Monotone (density (flatVolume n b)) := by
  have h := (WallSlicing.clipped_ball_convex hm hk n b 0).monotoneOn_rightDeriv
  change Monotone (fun x => derivWithin (flatVolume n b) (Ioi x) x)
  simpa only [interior_univ, monotoneOn_univ, flatVolume] using h

/-- The gnomonic/Klein shell variable x/(1-κx) is increasing on the branch
where its denominator is positive. -/
theorem chart_mono (κ : ℝ) :
    MonotoneOn (fun x : ℝ => x / (1-κ*x)) {x | 0 < 1-κ*x} := by
  intro x hx y hy hxy
  apply (div_le_div_iff₀ hx hy).2
  nlinarith

/-- Compare the masses in adjacent equal intervals of the curved-shell
density. Here κ=1 gives x=sin²(r), and κ=-1 gives x=sinh²(r). -/
theorem two_cut_shell_increment (n : Fin 2 → WallSlicing.E 3) (b : Fin 2 → ℝ)
    (κ x h : ℝ) (hh : 0 ≤ h)
    (dom : ∀ z ∈ Icc (x-h) (x+h), 0 < 1-κ*z) :
    let f := fun z => density (flatVolume n b) (z/(1-κ*z))
    (∫ z in (x-h)..x, f z) ≤ ∫ z in x..(x+h), f z := by
  dsimp only
  let f := fun z => density (flatVolume n b) (z/(1-κ*z))
  change (∫ z in (x-h)..x, f z) ≤ ∫ z in x..(x+h), f z
  have hm : MonotoneOn f (Icc (x-h) (x+h)) :=
    fun i hi j hj hij => ridge_density_mono (by decide) (by decide) n b
      (chart_mono κ (dom i hi) (dom j hj) hij)
  have h₁ : x-h ≤ x := by linarith
  have h₂ : x ≤ x+h := by linarith
  have hm₁ := hm.mono (Icc_subset_Icc le_rfl h₂)
  have hm₂ := hm.mono (Icc_subset_Icc h₁ le_rfl)
  have hi₁ : IntervalIntegrable f volume (x-h) x :=
    (by simpa [uIcc_of_le h₁] using hm₁ : MonotoneOn f (uIcc (x-h) x)).intervalIntegrable
  have hi₂ : IntervalIntegrable f volume x (x+h) :=
    (by simpa [uIcc_of_le h₂] using hm₂ : MonotoneOn f (uIcc x (x+h))).intervalIntegrable
  have a := intervalIntegral.integral_mono_on h₁ hi₁ (intervalIntegrable_const (c:=f x))
    (fun z hz => hm₁ hz ⟨h₁,le_rfl⟩ hz.2)
  have c := intervalIntegral.integral_mono_on h₂ (intervalIntegrable_const (c:=f x)) hi₂
    (fun z hz => hm₂ ⟨le_rfl,h₂⟩ hz hz.1)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at a c
  linarith

/-- Plug the published clipped-ball convexity into the four-dimensional
finite-difference comparison, with each ridge allowed its own quadratic shift.
The first variation is an explicit hypothesis. -/
theorem shell_flux_comparison {J : Type*} [Fintype J] {m k : ℕ}
    (hm : 3 ≤ m) (hk : k < m) (F : ℝ → ℝ → ℝ) (w off : ℝ → J → ℝ)
    (n : ℝ → J → Fin k → WallSlicing.E m) (b : ℝ → J → Fin k → ℝ)
    (hc : ∀ s, 0 ≤ s → ContinuousOn (fun t => F t s) (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, ∀ s, 0 ≤ s → HasDerivAt (fun u => F u s)
      (∑ j, w t j * flatVolume (n t j) (b t j) (s-off t j)) t)
    (hw : ∀ t ∈ Ioo (0:ℝ) 1, ∀ j, 0 ≤ w t j) {h : ℝ} (hh : 0 ≤ h) :
    VolumeDescent.difference (F 0) h ≤ VolumeDescent.difference (F 1) h := by
  apply SecondVariationComparison.monotone_of_flux F w
    (fun t j s => flatVolume (n t j) (b t j) (s-off t j)) hc hd hw _ hh
  intro t _ j
  obtain ⟨_,cv⟩ := WallSlicing.clipped_ball_convex hm hk (n t j) (b t j) 0
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a c ha hb hab
  specialize cv (mem_univ (x-off t j)) (mem_univ (y-off t j)) ha hb hab
  simp only [smul_eq_mul] at cv ⊢
  have id' : a*x+c*y-off t j = a*(x-off t j)+c*(y-off t j) := by
    nlinarith [congrArg (fun u : ℝ => u * off t j) hab]
  simpa only [flatVolume,id'] using cv

/-- The symmetric endpoints have equal time coordinate C in the rest
frame of the middle point. Their hyperbolic cosine is at most 2C²-1. -/
theorem lorentz_triangle_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (C : ℝ) (hu : ‖u‖^2 = C^2-1) (hv : ‖v‖^2 = C^2-1) :
    C^2 - inner u v ≤ 2*C^2-1 := by
  have h := norm_add_sq_real u v
  nlinarith [sq_nonneg ‖u+v‖]

/-- The endpoints lie on the unit hyperbola with outer time/space
coordinates (5/4, ±3/4) and (17/8, ±15/8). All three distances expand. -/
theorem lorentz_counterexample_data :
    ((5/4:ℝ)^2-(3/4)^2=1) ∧ ((17/8:ℝ)^2-(15/8)^2=1) ∧
    (5/4:ℝ)<17/8 ∧ (5/4:ℝ)^2+(3/4)^2<(17/8)^2+(15/8)^2 ∧
    ((5/4:ℝ)+17/8)/2=27/16 ∧
    (((5/4:ℝ)^2+(3/4)^2)+((17/8)^2+(15/8)^2))/2=325/64 := by norm_num

theorem lorentz_midpoint_impossible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ¬ ∃ u v : E, ‖u‖^2=(27/16:ℝ)^2-1 ∧ ‖v‖^2=(27/16:ℝ)^2-1 ∧
      (27/16:ℝ)^2-inner u v=325/64 := by
  rintro ⟨u,v,hu,hv,hpair⟩
  have bad := lorentz_triangle_bound u v _ hu hv
  rw [hpair] at bad
  norm_num at bad

#print axioms spherical_gram_path
#print axioms ridge_density_mono
#print axioms chart_mono
#print axioms two_cut_shell_increment
#print axioms shell_flux_comparison
#print axioms lorentz_triangle_bound
#print axioms lorentz_counterexample_data
#print axioms lorentz_midpoint_impossible
end CurvedKP
