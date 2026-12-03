import FourNormalDifference
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

/-! The codimension-four section identity for finite unions and intersections
of Euclidean balls. Block coordinates use the Euclidean squared distance and
product Lebesgue measure. -/
noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace FourNormalSections
open FourNormalDifference

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev E4 := E 4
variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

def liftBall (p : (E d)) (r s : ℝ) : Set ((E d) × E4) :=
  {xy | dist xy.1 p ^ 2 + ‖xy.2‖ ^ 2 ≤ r ^ 2 + s}

def height (p : ι → (E d)) (r : ι → ℝ) (i : ι) (x : (E d)) : ℝ :=
  r i ^ 2 - dist x (p i) ^ 2

def high (p : ι → (E d)) (r : ι → ℝ) (x : (E d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => height p r i x)

def low (p : ι → (E d)) (r : ι → ℝ) (x : (E d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => height p r i x)

def shape (m : (E d) → ℝ) (s : ℝ) : Set ((E d) × E4) :=
  {xy | ‖xy.2‖ ^ 2 ≤ m xy.1 + s}

theorem high_continuous (p : ι → (E d)) (r : ι → ℝ) : Continuous (high p r) :=
  Continuous.finset_sup'_apply _ (fun _ _ => continuous_const.sub ((continuous_id.dist continuous_const).pow 2))

theorem low_continuous (p : ι → (E d)) (r : ι → ℝ) : Continuous (low p r) :=
  Continuous.finset_inf'_apply _ (fun _ _ => continuous_const.sub ((continuous_id.dist continuous_const).pow 2))

theorem union_eq (p : ι → (E d)) (r : ι → ℝ) (s : ℝ) :
    (⋃ i, liftBall (p i) (r i) s) = shape (high p r) s := by
  ext xy
  simp only [Set.mem_iUnion, liftBall, shape, Set.mem_setOf_eq, high, ← sub_le_iff_le_add,
    Finset.le_sup'_iff, Finset.mem_univ, true_and, height]
  exact exists_congr (fun i => by constructor <;> intro h <;> linarith)

theorem inter_eq (p : ι → (E d)) (r : ι → ℝ) (s : ℝ) :
    (⋂ i, liftBall (p i) (r i) s) = shape (low p r) s := by
  ext xy
  simp only [Set.mem_iInter, liftBall, shape, Set.mem_setOf_eq, low, ← sub_le_iff_le_add,
    Finset.le_inf'_iff, Finset.mem_univ, forall_const, height]
  exact forall_congr' (fun i => by constructor <;> intro h <;> linarith)

theorem base_union (p : ι → (E d)) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    {x | 0 ≤ high p r x} = ⋃ i, Metric.closedBall (p i) (r i) := by
  ext x
  simp only [Set.mem_setOf_eq, high, Finset.le_sup'_iff, Finset.mem_univ, true_and,
    height, Set.mem_iUnion, Metric.mem_closedBall]
  exact exists_congr (fun i => by
    rw [sub_nonneg, sq_le_sq₀ dist_nonneg (hr i)])

theorem base_inter (p : ι → (E d)) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    {x | 0 ≤ low p r x} = ⋂ i, Metric.closedBall (p i) (r i) := by
  ext x
  simp only [Set.mem_setOf_eq, low, Finset.le_inf'_iff, Finset.mem_univ, forall_const,
    height, Set.mem_iInter, Metric.mem_closedBall]
  exact forall_congr' (fun i => by
    rw [sub_nonneg, sq_le_sq₀ dist_nonneg (hr i)])


def unitVolume : ℝ := Real.pi^2 / 2

theorem unitVolume_pos : 0 < unitVolume := by unfold unitVolume; positivity

theorem fiber_volume (u : ℝ) :
    volume {v : E4 | ‖v‖^2 ≤ u} = ENNReal.ofReal (squarePositive u) * ENNReal.ofReal unitVolume := by
  by_cases hu : 0 ≤ u
  · have eqball : {v : E4 | ‖v‖^2 ≤ u} = closedBall 0 (Real.sqrt u) := by
      ext v
      simp only [mem_setOf_eq, mem_closedBall, dist_zero_right]
      rw [← sq_le_sq₀ (norm_nonneg v) (Real.sqrt_nonneg _), Real.sq_sqrt hu]
    rw [eqball, InnerProductSpace.volume_closedBall_of_dim_even (k:=2) (by simp [E4,E])]
    simp only [finrank_euclideanSpace_fin, Nat.factorial, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_mul, squarePositive, max_eq_left hu, unitVolume]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    have h : Real.sqrt u ^ 4 = u^2 := by
      calc Real.sqrt u ^4 = (Real.sqrt u ^2)^2 := by ring
           _ = u^2 := by rw [Real.sq_sqrt hu]
    simp [h]
  · have he : {v : E4 | ‖v‖^2 ≤ u} = ∅ :=
      Set.Subset.antisymm (fun v hv => (hu ((sq_nonneg ‖v‖).trans hv)).elim) (empty_subset _)
    simp [he,squarePositive,max_eq_right (le_of_not_ge hu)]

theorem real_volume (m : E d → ℝ) (hm : Continuous m) (s : ℝ) :
    (volume.prod volume).real (shape m s) = unitVolume * ∫ x, squarePositive (m x+s) := by
  have hs : MeasurableSet (shape m s) :=
    (isClosed_le (continuous_snd.norm.pow 2) ((hm.comp continuous_fst).add continuous_const)).measurableSet
  have he : (volume.prod volume) (shape m s) =
      ∫⁻ x, ENNReal.ofReal (squarePositive (m x+s)) * ENNReal.ofReal unitVolume := by
    rw [Measure.prod_apply hs]
    exact lintegral_congr (fun x => fiber_volume (m x+s))
  rw [measureReal_def, he, lintegral_mul_const' _ _ (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal unitVolume_pos.le, mul_comm]
  congr 1
  have h := integral_toReal (μ := (volume : Measure (E d)))
    (f := fun x => ENNReal.ofReal (squarePositive (m x+s)))
    (by unfold squarePositive; fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))
  have hn (x : E d) : 0 ≤ squarePositive (m x+s) := sq_nonneg _
  simpa only [ENNReal.toReal_ofReal (hn _)] using h.symm

private theorem integrable_square {m : E d → ℝ} (hm : Continuous m)
    {M : ℝ} (hM : ∀ x, m x ≤ M) (hfinite : volume {x | -(2:ℝ) ≤ m x} < ⊤)
    {s : ℝ} (hs : s ≤ 2) : Integrable (fun x => squarePositive (m x+s)) volume := by
  let B := {x : E d | -2 ≤ m x}
  have hB : MeasurableSet B := measurableSet_le measurable_const hm.measurable
  let g := B.indicator (fun _ : E d => squarePositive (M+2))
  have hg : Integrable g volume :=
    (integrable_indicator_iff hB).mpr (integrableOn_const.mpr (.inr hfinite))
  apply hg.mono' (((hm.add continuous_const).max continuous_const).pow 2).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hx : x ∈ B
  · rw [show g x = squarePositive (M+2) from indicator_of_mem hx _]
    exact (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).mpr
      (max_le_max_right _ (by linarith [hM x]))
  · have hlt : ¬ -2 ≤ m x := hx
    rw [show g x = 0 from indicator_of_not_mem hx _]
    simp [squarePositive, max_eq_right (by linarith : m x+s ≤ 0)]

/-- Normalized second forward differences recover π² times the base volume,
including points where the four-dimensional fiber degenerates to a singleton. -/
theorem section_limit (m : E d → ℝ) (hm : Continuous m) {M : ℝ} (hM : ∀ x, m x ≤ M)
    (hfinite : volume {x | -2 ≤ m x} < ⊤) :
    let V := fun s => (volume.prod volume).real (shape m s)
    Tendsto (fun h => (V (2*h) - 2*V h + V 0)/h^2) (𝓝[>] 0)
      (𝓝 (Real.pi^2 * volume.real {x | 0 ≤ m x})) := by
  dsimp only
  have lim := (integral_limit volume m hm.measurable hfinite).const_mul unitVolume
  have hc : unitVolume * (2 * volume.real {x | 0 ≤ m x}) =
      Real.pi^2 * volume.real {x | 0 ≤ m x} := by unfold unitVolume; ring
  rw [hc] at lim
  apply lim.congr'
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hsmall] with h hh
  have h2 := integrable_square hm hM hfinite (s:=2*h) (by linarith)
  have h1 := integrable_square hm hM hfinite (s:=h) (by linarith)
  have h0 := integrable_square hm hM hfinite (s:=0) (by norm_num)
  unfold second
  simp only [real_volume m hm, integral_div]
  have h0' : Integrable (fun x => squarePositive (m x)) volume := by simpa using h0
  have hc1 : Integrable (fun x => 2*squarePositive (m x+h)) volume := h1.const_mul 2
  have hc2 : Integrable (fun x => squarePositive (m x+2*h)-2*squarePositive (m x+h)) volume := h2.sub hc1
  rw [integral_add hc2 h0', integral_sub h2 hc1, integral_const_mul]
  simp
  ring

private def maxSqRadius (r : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => r i ^ 2)

variable (p : ι → E d) (r : ι → ℝ)

private theorem high_bounded (x : E d) : high p r x ≤ maxSqRadius r := by
  refine Finset.sup'_le _ _ (fun i _ => ?_)
  exact (sub_le_self _ (sq_nonneg (dist x (p i)))).trans
    (Finset.le_sup' (fun j => r j ^ 2) (Finset.mem_univ i))

private theorem low_le_high (x : E d) : low p r x ≤ high p r x :=
  (Finset.inf'_le (fun i => height p r i x) (Finset.mem_univ (Classical.arbitrary ι))).trans
    (Finset.le_sup' (fun i => height p r i x) (Finset.mem_univ (Classical.arbitrary ι)))

private theorem high_finite : volume {x | -2 ≤ high p r x} < ⊤ := by
  let balls := fun i => Metric.closedBall (p i) (Real.sqrt (r i ^ 2 + 2))
  have hcompact : IsCompact (⋃ i, balls i) := isCompact_iUnion (fun _ => isCompact_closedBall _ _)
  apply lt_of_le_of_lt (b := volume (⋃ i, balls i)) _ hcompact.measure_lt_top
  apply measure_mono
  intro x hx
  obtain ⟨i,_,hi⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).mp (show -2 ≤ high p r x from hx)
  refine Set.mem_iUnion.mpr ⟨i, Real.le_sqrt_of_sq_le ?_⟩
  unfold height at hi
  linarith

private theorem low_finite : volume {x | -2 ≤ low p r x} < ⊤ :=
  (measure_mono (show {x | -2 ≤ low p r x} ⊆ {x | -2 ≤ high p r x} from
    fun x h => le_trans h (low_le_high p r x))).trans_lt (high_finite p r)


theorem union_endpoint_limit (hr : ∀ i, 0 ≤ r i) :
    let V := fun s => (volume.prod volume).real (⋃ i, liftBall (p i) (r i) s)
    Tendsto (fun h => (V (2*h) - 2*V h + V 0)/h^2) (𝓝[>] 0)
      (𝓝 (Real.pi^2 * volume.real (⋃ i, closedBall (p i) (r i)))) := by
  have h := section_limit (high p r) (high_continuous p r) (high_bounded p r) (high_finite p r)
  simpa only [union_eq, base_union p r hr] using h

theorem inter_endpoint_limit (hr : ∀ i, 0 ≤ r i) :
    let V := fun s => (volume.prod volume).real (⋂ i, liftBall (p i) (r i) s)
    Tendsto (fun h => (V (2*h) - 2*V h + V 0)/h^2) (𝓝[>] 0)
      (𝓝 (Real.pi^2 * volume.real (⋂ i, closedBall (p i) (r i)))) := by
  have h := section_limit (low p r) (low_continuous p r)
    (fun x => (low_le_high p r x).trans (high_bounded p r x)) (low_finite p r)
  simpa only [inter_eq, base_inter p r hr] using h

#print axioms section_limit
#print axioms union_endpoint_limit
#print axioms inter_endpoint_limit
end FourNormalSections
