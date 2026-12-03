import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Cylindrical-coordinate integral for an actual three-dimensional ball with two plane cuts. -/
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace WedgePolar

def cuts (a b α : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.1 ∧ b ≤ cos α*p.1+sin α*p.2}

def wedge (a b α s : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1 ∈ cuts a b α ∧ p.1.1^2+p.1.2^2+p.2^2 ≤ s}

def angles (a b α r : ℝ) : Set ℝ :=
  {θ | a ≤ r*cos θ ∧ b ≤ r*cos (θ-α)}

theorem chord (u : ℝ) : volume {z : ℝ | z^2 ≤ u} = ENNReal.ofReal (2*sqrt u) := by
  by_cases hu : 0 ≤ u
  · have he : {z : ℝ | z^2 ≤ u} = Icc (-sqrt u) (sqrt u) := by
      ext z
      simp only [mem_setOf_eq, mem_Icc]
      rw [← sq_abs z, ← sq_sqrt hu, sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _), abs_le, Real.sqrt_sq (sqrt_nonneg _)]
    rw [he, volume_Icc]
    congr 1; ring
  · have he : {z : ℝ | z^2 ≤ u} = ∅ :=
      Subset.antisymm (fun z hz => (hu ((sq_nonneg z).trans hz)).elim) (empty_subset _)
    simp [he, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hu)]

theorem cuts_measurable (a b α : ℝ) : MeasurableSet (cuts a b α) :=
  (isClosed_le continuous_const continuous_fst).measurableSet.inter
  (isClosed_le continuous_const
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))).measurableSet

theorem angles_measurable (a b α r : ℝ) : MeasurableSet (angles a b α r) :=
  (isClosed_le continuous_const (continuous_const.mul continuous_cos)).measurableSet.inter
  (isClosed_le continuous_const
    (continuous_const.mul (continuous_cos.comp (continuous_id.sub continuous_const)))).measurableSet

def planarDensity (a b α s : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  (cuts a b α).indicator (fun q => ENNReal.ofReal (2*sqrt (s-(q.1^2+q.2^2)))) p

theorem fubini (a b α s : ℝ) : volume (wedge a b α s) = ∫⁻ p, planarDensity a b α s p := by
  classical
  have hm : MeasurableSet (wedge a b α s) := (measurable_fst (cuts_measurable a b α)).inter
    (isClosed_le (((continuous_fst.fst.pow 2).add (continuous_fst.snd.pow 2)).add
      (continuous_snd.pow 2)) continuous_const).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  apply lintegral_congr
  intro p
  unfold planarDensity
  by_cases hp : p ∈ cuts a b α
  · rw [indicator_of_mem hp]
    convert chord (s-(p.1^2+p.2^2)) using 2
    ext z
    change (p ∈ cuts a b α ∧ p.1^2+p.2^2+z^2 ≤ s) ↔ z^2 ≤ s-(p.1^2+p.2^2)
    rw [and_iff_right hp, le_sub_iff_add_le, add_comm]
  · simp [wedge, hp]

theorem density_polar (a b α s r θ : ℝ) :
    planarDensity a b α s (polarCoord.symm (r,θ)) =
      (angles a b α r).indicator (fun _ => ENNReal.ofReal (2*sqrt (s-r^2))) θ := by
  classical
  have ha : polarCoord.symm (r,θ) ∈ cuts a b α ↔ θ ∈ angles a b α r := by
    simp only [polarCoord_symm_apply, cuts, angles, mem_setOf_eq, cos_sub]
    ring_nf
  have h : (r*cos θ)^2+(r*sin θ)^2 = r^2 := by
    nlinarith [congrArg (· * r^2) (sin_sq_add_cos_sq θ)]
  by_cases ht : θ ∈ angles a b α r
  · rw [planarDensity, indicator_of_mem (ha.mpr ht), indicator_of_mem ht]
    simp only [polarCoord_symm_apply, h]
  · rw [planarDensity, indicator_of_not_mem (fun hk => ht (ha.mp hk)), indicator_of_not_mem ht]

theorem cylindrical (a b α s : ℝ) :
    volume (wedge a b α s) = ∫⁻ r in Ioi 0,
      (ENNReal.ofReal r * ENNReal.ofReal (2*sqrt (s-r^2))) *
        volume (angles a b α r ∩ Ioo (-π) π) := by
  classical
  let f := planarDensity a b α s
  have hmeas : Measurable f := by
    unfold f planarDensity
    exact Measurable.indicator (by fun_prop) (cuts_measurable ..)
  let g := fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (polarCoord.symm p)
  have hg : Measurable g := by
    apply Measurable.mul (by fun_prop)
    apply hmeas.comp
    change Measurable (fun p : ℝ × ℝ => (p.1*cos p.2, p.1*sin p.2))
    fun_prop
  rw [fubini, ← lintegral_comp_polarCoord_symm]
  change (∫⁻ p in Ioi 0 ×ˢ Ioo (-π) π, g p ∂(volume.prod volume)) = _
  rw [setLIntegral_prod _ hg.aemeasurable]
  apply lintegral_congr; intro r
  simp only [g, f, density_polar]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator (angles_measurable ..),
    lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply (angles_measurable ..)]
  ring
#print axioms cylindrical
end WedgePolar
