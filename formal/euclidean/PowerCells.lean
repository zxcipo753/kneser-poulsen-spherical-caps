import FourNormalSections
import Mathlib.MeasureTheory.Group.Measure

/-! Weighted Voronoi cells give a finite, almost disjoint decomposition
of a union of balls, and their farthest-site counterparts do the same for
a common intersection. Subtracting one common shift leaves every wall fixed. -/
noncomputable section
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
namespace PowerCells
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
abbrev E (κ : Type*) [Fintype κ] := EuclideanSpace ℝ κ

def power (a : E κ) (r : ℝ) (x : E κ) := dist x a ^ 2 - r^2

theorem null_level {v : E κ} (hv : v ≠ 0) (k : ℝ) : volume {x : E κ | ⟪x,v⟫ = k} = 0 := by
  let A : AffineSubspace ℝ (E κ) :=
    { carrier := {x | ⟪x,v⟫ = k}
      smul_vsub_vadd_mem := by
        intro c a b z ha hb hz
        change ⟪c • (a-b)+z,v⟫ = k
        change ⟪a,v⟫ = k at ha
        change ⟪b,v⟫ = k at hb
        change ⟪z,v⟫ = k at hz
        rw [inner_add_left, real_inner_smul_left, inner_sub_left, ha,hb,hz]
        ring }
  apply Measure.addHaar_affineSubspace volume A
  intro h
  have all_mem (x : E κ) : x ∈ A := by rw [h]; trivial
  have h0 : ⟪(0:E κ),v⟫ = k := all_mem 0
  have hh : ⟪v,v⟫ = k := all_mem v
  simp at h0
  exact hv (inner_self_eq_zero.mp (hh.trans h0.symm))

theorem ties_null {a b : E κ} (hab : a ≠ b) (r s : ℝ) :
    volume {x | power a r x = power b s x} = 0 := by
  apply measure_mono_null _ (null_level (sub_ne_zero.mpr hab) ((‖a‖^2 - ‖b‖^2 - r^2 + s^2)/2))
  intro x hx
  change ⟪x,a-b⟫ = _
  rw [inner_sub_right]
  change dist x a^2 - r^2 = dist x b^2 - s^2 at hx
  rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real] at hx
  linarith

def cell (p : ι → E κ) (r : ι → ℝ) (s : ℝ) (far : Bool) (i : ι) : Set (E κ) :=
  {x | power (p i) (r i) x ≤ s ∧ ∀ j,
    if far then power (p j) (r j) x ≤ power (p i) (r i) x
    else power (p i) (r i) x ≤ power (p j) (r j) x}

theorem cover_near (p : ι → E κ) (r : ι → ℝ) (s : ℝ) :
    (⋃ i, cell p r s false i) = ⋃ i, {x | power (p i) (r i) x ≤ s} := by
  classical
  ext x
  simp only [Set.mem_iUnion,cell,Set.mem_setOf_eq, Bool.false_eq_true, if_false]
  constructor
  · rintro ⟨i,hi,_⟩; exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun j => power (p j) (r j) x) Finset.univ_nonempty
    exact ⟨j,(hj i (Finset.mem_univ i)).trans hi,fun k => hj k (Finset.mem_univ k)⟩

theorem cover_far (p : ι → E κ) (r : ι → ℝ) (s : ℝ) :
    (⋃ i, cell p r s true i) = ⋂ i, {x | power (p i) (r i) x ≤ s} := by
  classical
  ext x
  simp only [Set.mem_iUnion,Set.mem_iInter,cell,Set.mem_setOf_eq,if_true]
  constructor
  · rintro ⟨i,hi,h⟩ k; exact (h k).trans hi
  · intro h
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => power (p j) (r j) x) Finset.univ_nonempty
    exact ⟨j,h j,fun k => hj k (Finset.mem_univ k)⟩

theorem cell_measurable (p : ι → E κ) (r : ι → ℝ) (s : ℝ) (far : Bool) (i : ι) :
    MeasurableSet (cell p r s far i) := by
  have hp (j : ι) : Continuous (power (p j) (r j)) := (continuous_id.dist continuous_const).pow 2 |>.sub continuous_const
  have hc : IsClosed {x | power (p i) (r i) x ≤ s} := isClosed_le (hp i) continuous_const
  cases far
  · have hh := hc.inter (isClosed_iInter (fun j => isClosed_le (hp i) (hp j)))
    exact hh.measurableSet.congr (by ext; simp [cell])
  · have hh := hc.inter (isClosed_iInter (fun j => isClosed_le (hp j) (hp i)))
    exact hh.measurableSet.congr (by ext; simp [cell])

theorem sum_cells (p : ι → E κ) (inj : Function.Injective p) (r : ι → ℝ) (s : ℝ) (far : Bool) :
    volume (⋃ i, cell p r s far i) = ∑ i, volume (cell p r s far i) := by
  classical
  rw [← tsum_fintype, measure_iUnion₀ _ (fun i => (cell_measurable p r s far i).nullMeasurableSet)]
  intro i j hij
  apply measure_mono_null _ (ties_null (inj.ne hij) (r i) (r j))
  intro x hx
  have h := hx.1.2 j
  have g := hx.2.2 i
  cases far
  · exact le_antisymm h g
  · exact le_antisymm g h

theorem centered_near (a b z : E κ) (r s : ℝ) :
    power a r (z+a) ≤ power b s (z+a) ↔
    2*⟪z,b-a⟫ ≤ ‖b-a‖^2+r^2-s^2 := by
  simp only [power,dist_eq_norm,add_sub_cancel_right]
  rw [show z+a-b = z-(b-a) by abel, norm_sub_sq_real]
  constructor <;> intro h <;> linarith


theorem centered_far (a b z : E κ) (r s : ℝ) :
    power b s (z+a) ≤ power a r (z+a) ↔
    ‖b-a‖^2+r^2-s^2 ≤ 2*⟪z,b-a⟫ := by
  simp only [power,dist_eq_norm,add_sub_cancel_right]
  rw [show z+a-b = z-(b-a) by abel, norm_sub_sq_real]
  constructor <;> intro h <;> linarith

def centeredCell (p : ι → E κ) (r : ι → ℝ) (s : ℝ) (far : Bool) (i : ι) : Set (E κ) :=
  {z | ‖z‖^2 ≤ r i ^ 2 + s ∧ ∀ j,
    let n := p j - p i
    let b := ‖n‖^2 + r i^2 - r j^2
    if far then b ≤ 2 * ⟪z,n⟫ else 2 * ⟪z,n⟫ ≤ b}

theorem centered_preimage (p : ι → E κ) (r : ι → ℝ) (s : ℝ) (far : Bool) (i : ι) :
    (fun z => z + p i) ⁻¹' cell p r s far i = centeredCell p r s far i := by
  ext z
  have hr : power (p i) (r i) (z + p i) ≤ s ↔ ‖z‖^2 ≤ r i^2+s := by
    simp only [power, dist_eq_norm, add_sub_cancel_right]
    constructor <;> intro h <;> linarith
  cases far <;> simp only [Set.mem_preimage,cell,centeredCell,Set.mem_setOf_eq,
    Bool.false_eq_true,if_false,if_true,hr,centered_near,centered_far]

theorem cell_volumes (p : ι → E κ) (inj : Function.Injective p)
    (r : ι → ℝ) (s : ℝ) (far : Bool) :
    volume (⋃ i, cell p r s far i) = ∑ i, volume (centeredCell p r s far i) := by
  rw [sum_cells p inj]
  apply Finset.sum_congr rfl
  intro i _
  rw [← centered_preimage]
  exact ((measurePreserving_add_right volume (p i)).measure_preimage (cell_measurable p r s far i).nullMeasurableSet).symm

theorem ball_power (p : E κ) (r s : ℝ) (h : 0 ≤ r^2 + s) :
    {x | power p r x ≤ s} = closedBall p (Real.sqrt (r^2 + s)) := by
  ext x
  simp only [Set.mem_setOf_eq,power,Metric.mem_closedBall,← sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt h]
  constructor <;> intro hh <;> linarith

theorem both_volumes (p : ι → E κ) (inj : Function.Injective p)
    (r : ι → ℝ) (s : ℝ) (hs : ∀ i, 0 ≤ r i^2 + s) :
    volume (⋃ i, closedBall (p i) (Real.sqrt (r i^2+s))) = ∑ i, volume (centeredCell p r s false i) ∧
    volume (⋂ i, closedBall (p i) (Real.sqrt (r i^2+s))) = ∑ i, volume (centeredCell p r s true i) := by
  constructor
  · simpa only [cover_near,ball_power _ _ _ (hs _)] using cell_volumes p inj r s false
  · simpa only [cover_far,ball_power _ _ _ (hs _)] using cell_volumes p inj r s true

#print axioms both_volumes
#print axioms ties_null
end PowerCells
