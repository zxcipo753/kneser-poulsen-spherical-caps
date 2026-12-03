import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology
namespace CurvedKP

/-- One-sided threshold smoothing converges to the measure of the closed common
intersection, for any finite measure. Equality cases require no boundary-null
assumption. In particular μ may be the spherical surface measure. -/
theorem closed_cap_limit {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (p : ι → X → ℝ) (mp : ∀ i, Measurable (p i))
    (a : ι → ℝ) (w : ℕ → ℝ) (lim : Tendsto w atTop (𝓝 0)) (h : ℕ → ι → ℝ → ℝ)
    (mh : ∀ n i, Measurable (h n i)) (range : ∀ n i s, h n i s ∈ Icc (0:ℝ) 1)
    (one : ∀ n i s, a i ≤ s → h n i s = 1)
    (zero : ∀ n i s, s < a i-w n → h n i s = 0) :
    Tendsto (fun n => ∫ x, ∏ i, h n i (p i x) ∂μ) atTop (𝓝 (μ.real {x | ∀ i, a i ≤ p i x})) := by
  classical
  let K := {x | ∀ i, a i ≤ p i x}
  have mK : MeasurableSet K := by
    dsimp [K]; simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (mp i)
  rw [← integral_indicator_one (μ:=μ) mK]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro n
    exact (Finset.measurable_prod _ fun i _ => (mh n i).comp (mp i)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg fun i _ => (range n i _).1)]
    exact Finset.prod_le_one (fun i _ => (range n i _).1) (fun i _ => (range n i _).2)
  · apply ae_of_all
    intro x
    by_cases hx : ∀ i, a i ≤ p i x
    · have eq (n : ℕ) : (∏ i, h n i (p i x)) = 1 := Finset.prod_eq_one (fun i _ => one n i _ (hx i))
      simpa only [eq,indicator_of_mem (show x ∈ K from hx),Pi.one_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
    · obtain ⟨i,bad⟩ := not_forall.mp hx
      have ev := lim.eventually_lt_const (sub_pos.mpr (lt_of_not_ge bad))
      have eq : (fun n => ∏ j, h n j (p j x)) =ᶠ[atTop] fun _ => (0:ℝ) := by
        filter_upwards [ev] with n hn
        exact Finset.prod_eq_zero (Finset.mem_univ i) (zero n i _ (by linarith))
      rw [indicator_of_not_mem (show x ∉ K from hx)]
      exact Tendsto.congr' eq.symm tendsto_const_nhds

/-- Polar disintegration of a general (non-radial) endpoint weight in actual
Lebesgue measure. The angular factor is the canonical surface measure. -/
theorem weighted_spherical_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (g : ℝ → ℝ) (F : E → ℝ)
    (hi : Integrable (fun z : sphere (0:E) 1 × Ioi (0:ℝ) =>
      g ((z.2:ℝ)^2)*F ((z.2:ℝ) • (z.1:E)))
      (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E-1)))) :
    (∫ x, g (‖x‖^2)*F x ∂μ) = ∫ r : Ioi (0:ℝ),
      g ((r:ℝ)^2)*(∫ v : sphere (0:E) 1, F ((r:ℝ) • (v:E)) ∂μ.toSphere)
      ∂Measure.volumeIoiPow (Module.finrank ℝ E-1) := by
  let P := homeomorphUnitSphereProd E
  let H := fun z : sphere (0:E) 1 × Ioi (0:ℝ) => g ((z.2:ℝ)^2)*F ((z.2:ℝ) • (z.1:E))
  have norm (x : ({0}ᶜ : Set E)) : ((P x).2:ℝ) = ‖(x:E)‖ := rfl
  have rec (x : ({0}ᶜ : Set E)) : ((P x).2:ℝ) • ((P x).1:E) = (x:E) :=
    congrArg Subtype.val (P.symm_apply_apply x)
  have polar := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp P.measurableEmbedding H
  change (∫ x : ({0}ᶜ : Set E), H (P x) ∂μ.comap Subtype.val) = _ at polar
  have eq (x : ({0}ᶜ : Set E)) : H (P x) = g (‖(x:E)‖^2)*F x := by
    dsimp only [H]; rw [rec,norm]
  simp_rw [eq] at polar
  rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x => g (‖x‖^2)*F x),
    restrict_compl_singleton] at polar
  rw [polar,integral_prod_symm H hi]
  apply integral_congr_ae
  apply ae_of_all
  intro r
  dsimp only [H]
  rw [integral_const_mul]


/-- Quantitative recovery of actual surface measure from a normalized radial
shell. The error is controlled by the Lipschitz constant and the radial width. -/
theorem shell_to_surface {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (g : ℝ → ℝ) (F : E → ℝ) (cF : Continuous F)
    (ε L : ℝ) (hL : 0 ≤ L) (lip : ∀ x y, |F x-F y| ≤ L*dist x y)
    (nonneg : ∀ t, 0 ≤ g t) (cut : ∀ r : Ioi (0:ℝ), ε < |(r:ℝ)-1| → g ((r:ℝ)^2)=0)
    (iw : Integrable (fun r : Ioi (0:ℝ) => g ((r:ℝ)^2)) (Measure.volumeIoiPow (Module.finrank ℝ E-1)))
    (mass : (∫ r : Ioi (0:ℝ), g ((r:ℝ)^2) ∂Measure.volumeIoiPow (Module.finrank ℝ E-1))=1)
    (hi : Integrable (fun z : sphere (0:E) 1 × Ioi (0:ℝ) => g ((z.2:ℝ)^2)*F ((z.2:ℝ) • (z.1:E)))
      (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E-1)))) :
    |(∫ x, g (‖x‖^2)*F x ∂μ) - ∫ v : sphere (0:E) 1, F (v:E) ∂μ.toSphere| ≤
      L*ε*μ.toSphere.real univ := by
  let ν := Measure.volumeIoiPow (Module.finrank ℝ E-1)
  let w := fun r : Ioi (0:ℝ) => g ((r:ℝ)^2)
  let A := fun r : Ioi (0:ℝ) => ∫ v : sphere (0:E) 1, F ((r:ℝ) • (v:E)) ∂μ.toSphere
  let C := ∫ v : sphere (0:E) 1, F (v:E) ∂μ.toSphere
  let M := L*ε*μ.toSphere.real univ
  have norms (v : sphere (0:E) 1) : ‖(v:E)‖=1 := by simp
  have bound (r : Ioi (0:ℝ)) (hr : |(r:ℝ)-1| ≤ ε) : |A r-C| ≤ M := by
    have integr (φ : sphere (0:E) 1 → ℝ) (h : Continuous φ) : Integrable φ μ.toSphere :=
      h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp only [A,C]
    have i₁ : Integrable (fun v : sphere (0:E) 1 => F ((r:ℝ) • (v:E))) μ.toSphere := integr _ (by fun_prop)
    have i₂ : Integrable (fun v : sphere (0:E) 1 => F (v:E)) μ.toSphere := integr _ (by fun_prop)
    rw [← integral_sub i₁ i₂]
    rw [← Real.norm_eq_abs]
    dsimp only [M]
    apply norm_integral_le_of_norm_le_const
    apply ae_of_all
    intro v
    change |F ((r:ℝ) • (v:E))-F (v:E)| ≤ _
    apply (lip _ _).trans
    apply mul_le_mul_of_nonneg_left _ hL
    rw [dist_eq_norm, show (r:ℝ) • (v:E)-(v:E) = ((r:ℝ)-1) • (v:E) by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,norms v,mul_one]
    exact hr
  have ia : Integrable (fun r => w r*A r) ν := by
    have tmp := hi.integral_prod_right
    simpa only [A,w,integral_const_mul] using tmp
  have val : (∫ r, w r*C ∂ν) = C := by rw [integral_mul_const,mass,one_mul]
  rw [weighted_spherical_polar μ g F hi]
  change |(∫ r, w r*A r ∂ν)-C| ≤ M
  rw [← val, ← integral_sub ia (iw.mul_const C)]
  calc
    _ ≤ ∫ r, ‖w r*A r-w r*C‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ r, w r*M ∂ν := by
      apply integral_mono (ia.sub (iw.mul_const C)).norm (iw.mul_const M)
      intro r
      change ‖w r*A r-w r*C‖ ≤ w r*M
      rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (nonneg _)]
      by_cases hr : |(r:ℝ)-1| ≤ ε
      · exact mul_le_mul_of_nonneg_left (bound r hr) (nonneg _)
      · simp [w,cut r (lt_of_not_ge hr)]
    _ = M := by rw [integral_mul_const,mass,one_mul]

#print axioms shell_to_surface

#print axioms closed_cap_limit
#print axioms weighted_spherical_polar
end CurvedKP
