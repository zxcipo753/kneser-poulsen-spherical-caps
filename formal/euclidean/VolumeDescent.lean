import LiftFour

/-! Recover ordinary base-dimensional volumes from second differences in
the actual Euclidean ambient space with four extra coordinates. -/
noncomputable section
open MeasureTheory Set Metric Filter Topology
open FourNormalSections LiftFour
namespace VolumeDescent
variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

def unionAt (p : ι → Lift d) (r : ι → ℝ) (s : ℝ) : ℝ :=
  volume.real (⋃ i, closedBall (p i) (Real.sqrt (r i^2 + s)))

def interAt (p : ι → Lift d) (r : ι → ℝ) (s : ℝ) : ℝ :=
  volume.real (⋂ i, closedBall (p i) (Real.sqrt (r i^2 + s)))

def difference (V : ℝ → ℝ) (h : ℝ) : ℝ := V (2*h) - 2*V h + V 0

theorem union_limit (p : ι → E d) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    Tendsto (fun h => difference (unionAt (fun i => flat (p i)) r) h / h^2) (𝓝[>] 0)
      (𝓝 (Real.pi^2 * volume.real (⋃ i, closedBall (p i) (r i)))) := by
  apply (union_endpoint_limit p r hr).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  simp only [difference, unionAt, union_real p r (2*h) (by linarith),
    union_real p r h hp.le, union_real p r 0 le_rfl]

theorem inter_limit (p : ι → E d) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    Tendsto (fun h => difference (interAt (fun i => flat (p i)) r) h / h^2) (𝓝[>] 0)
      (𝓝 (Real.pi^2 * volume.real (⋂ i, closedBall (p i) (r i)))) := by
  apply (inter_endpoint_limit p r hr).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  simp only [difference, interAt, inter_real p r (2*h) (by linarith),
    inter_real p r h hp.le, inter_real p r 0 le_rfl]

theorem descend (p q : ι → E d) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hu : ∀ᶠ h in 𝓝[>] (0:ℝ), difference (unionAt (flat ∘ q) r) h ≤
      difference (unionAt (flat ∘ p) r) h)
    (hi : ∀ᶠ h in 𝓝[>] (0:ℝ), difference (interAt (flat ∘ p) r) h ≤
      difference (interAt (flat ∘ q) r) h) :
    volume (⋃ i, closedBall (q i) (r i)) ≤ volume (⋃ i, closedBall (p i) (r i)) ∧
    volume (⋂ i, closedBall (p i) (r i)) ≤ volume (⋂ i, closedBall (q i) (r i)) := by
  have unionFin (a : ι → E d) : volume (⋃ i, closedBall (a i) (r i)) ≠ ⊤ := (isCompact_iUnion (fun i => isCompact_closedBall (a i) (r i))).measure_lt_top.ne
  have interFin (a : ι → E d) : volume (⋂ i, closedBall (a i) (r i)) ≠ ⊤ :=
    measure_ne_top_of_subset (Set.iInter_subset _ (Classical.arbitrary ι)) measure_closedBall_lt_top.ne
  have hpi : 0 < Real.pi^2 := sq_pos_of_pos Real.pi_pos
  constructor
  · apply (ENNReal.toReal_le_toReal (unionFin q) (unionFin p)).mp
    apply (mul_le_mul_left hpi).mp
    exact le_of_tendsto_of_tendsto (union_limit q r hr) (union_limit p r hr)
      (hu.mono (fun h hh => div_le_div_of_nonneg_right hh (sq_nonneg h)))
  · apply (ENNReal.toReal_le_toReal (interFin p) (interFin q)).mp
    apply (mul_le_mul_left hpi).mp
    exact le_of_tendsto_of_tendsto (inter_limit p r hr) (inter_limit q r hr)
      (hi.mono (fun h hh => div_le_div_of_nonneg_right hh (sq_nonneg h)))

#print axioms descend
end VolumeDescent
