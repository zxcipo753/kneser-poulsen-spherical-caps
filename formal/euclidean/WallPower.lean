import WallGeometry
import PowerCells

/-! Real power-diagram walls in an isometric coordinate chart of their
radical hyperplane. The same chart is used at every squared-radius shift. -/
noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal
namespace WallSlicing

def joinCoords {m : ℕ} (h : ℝ) (z : E m) : E (m+1) := (split m).symm (h,z)

theorem head_join {m} (h : ℝ) (z : E m) : joinCoords h z 0 = h := by
  exact congrArg Prod.fst ((split m).apply_symm_apply (h,z))

theorem tail_join {m} (h : ℝ) (z : E m) : tail (joinCoords h z) = z := by
  exact congrArg Prod.snd ((split m).apply_symm_apply (h,z))

theorem dist_join {m} (h : ℝ) (z w : E m) :
    dist (joinCoords h z) (joinCoords h w) = dist z w := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_head_tail]
  have hh : (joinCoords h z - joinCoords h w) 0 = 0 := by
    change joinCoords h z 0 - joinCoords h w 0 = 0
    simp only [head_join,sub_self]
  have ht : tail (joinCoords h z - joinCoords h w) = z-w := by
    ext i
    exact congrArg₂ (· - ·) (congrArg (fun v : E m => v i) (tail_join h z))
      (congrArg (fun v : E m => v i) (tail_join h w))
  simp [hh, ht]

def chart {m} (a : E (m+1)) (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) (h : ℝ) (z : E m) :=
  R.symm (joinCoords h z) + a

theorem chart_isometry {m} (a : E (m+1)) (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) (h : ℝ) :
    Isometry (chart a R h) := by
  apply Isometry.of_dist_eq
  intro z w
  simp only [chart, dist_add_right, R.symm.dist_map, dist_join]

def intercept {m} (a v : E (m+1)) (r rv : ℝ) := (‖v-a‖^2+r^2-rv^2)/(2*‖v-a‖)

theorem diff_power {m} (a p : E (m+1)) (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) (r rp h : ℝ) (z : E m) :
    PowerCells.power p rp (chart a R h z) - PowerCells.power a r (chart a R h z) =
      ‖p-a‖^2+r^2-rp^2-2*((R (p-a)) 0*h + inner (tail (R (p-a))) z) := by
  let w := R.symm (joinCoords h z)
  have e : chart a R h z - p = w-(p-a) := by unfold chart w; abel
  have e' : chart a R h z - a = w := by simp [chart,w]
  have edot : (inner w (p-a) : ℝ) = (R (p-a)) 0*h + inner (tail (R (p-a))) z := by
    rw [real_inner_comm, ← R.inner_map_map, show R w = joinCoords h z by simp [w],
      inner_head_tail,head_join,tail_join]
  simp only [PowerCells.power,dist_eq_norm,e,e',norm_sub_sq_real,edot]
  ring

theorem radical_iff_head {m} (a v x : E (m+1)) (r rv : ℝ) (hv : v ≠ a)
    (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) (hR : R (v-a) = EuclideanSpace.single 0 ‖v-a‖) :
    PowerCells.power v rv x = PowerCells.power a r x ↔ (R (x-a)) 0 = intercept a v r rv := by
  let u := x-a
  have he : x-v = u-(v-a) := by unfold u; abel
  have edot : (inner u (v-a) : ℝ) = ‖v-a‖*(R u) 0 := by
    rw [real_inner_comm,← R.inner_map_map,hR,EuclideanSpace.inner_single_left]
    rfl
  have hne : (2:ℝ)*‖v-a‖ ≠ 0 := mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv))
  unfold PowerCells.power
  rw [dist_eq_norm,dist_eq_norm,he,norm_sub_sq_real, edot]
  change _ ↔ (R u) 0 = _
  rw [intercept, eq_div_iff hne]
  change ‖u‖^2 - 2*(‖v-a‖*(R u) 0) + ‖v-a‖^2 - rv^2 = ‖u‖^2-r^2 ↔ _
  constructor <;> intro h <;> linarith

/-- The chart is onto the whole radical hyperplane, including configurations
with different radii and an empty clipped common face. -/
theorem range_chart {m} (a v : E (m+1)) (r rv : ℝ) (hv : v ≠ a)
    (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) (hR : R (v-a) = EuclideanSpace.single 0 ‖v-a‖) :
    range (chart a R (intercept a v r rv)) =
      {x | PowerCells.power v rv x = PowerCells.power a r x} := by
  ext x
  rw [mem_setOf_eq,radical_iff_head a v x r rv hv R hR]
  constructor
  · rintro ⟨z,rfl⟩
    simp [chart, head_join]
  · intro hh
    refine ⟨tail (R (x-a)),?_⟩
    have e : joinCoords (intercept a v r rv) (tail (R (x-a))) = R (x-a) := by
      apply (split m).injective
      rw [joinCoords, (split m).apply_symm_apply, split_apply, hh]
    rw [chart,e,R.symm_apply_apply,sub_add_cancel]

def cutSlice {m k} (a : E (m+1)) (r : ℝ) (p : Fin k → E (m+1)) (rp : Fin k → ℝ)
    (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) (h : ℝ) (far : Bool) (s : ℝ) : Set (E m) :=
  {z | PowerCells.power a r (chart a R h z) ≤ s ∧ ∀ i,
    if far then PowerCells.power (p i) (rp i) (chart a R h z) ≤ PowerCells.power a r (chart a R h z)
    else PowerCells.power a r (chart a R h z) ≤ PowerCells.power (p i) (rp i) (chart a R h z)}

/-- Intrinsic volume of the clipped near and far power walls is convex in the
squared-radius shift, once the clipped-ball convexity in its own dimension is supplied. -/
theorem cutSlice_convex {m k} (hw : WallConvex m k)
    (a : E (m+1)) (r : ℝ) (p : Fin k → E (m+1)) (rp : Fin k → ℝ)
    (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) (h : ℝ) (far : Bool) :
    ConvexOn ℝ univ (fun s : ℝ => volume.real (cutSlice a r p rp R h far s)) := by
  let n := fun i => tail (R (p i - a))
  let b := fun i => (‖p i-a‖^2+r^2-(rp i)^2)/2 - R (p i-a) 0*h
  let n' := fun i => if far then n i else -n i
  let b' := fun i => if far then b i else -b i
  have he s : cutSlice a r p rp R h far s = region n' b' (s-(h^2-r^2)) := by
    ext z
    have hm : PowerCells.power a r (chart a R h z) = h^2+‖z‖^2-r^2 := by
      simp only [PowerCells.power,chart,dist_eq_norm,add_sub_cancel_right,R.symm.norm_map]
      rw [norm_sq_head_tail,head_join,tail_join]
    apply and_congr
    · change PowerCells.power a r (chart a R h z) ≤ s ↔ _
      rw [hm]
      constructor <;> intro h <;> linarith
    · apply forall_congr'
      intro i
      have hh := diff_power a (p i) R r (rp i) h z
      cases far
      · simp only [b',n',b,n,Bool.false_eq_true,if_false,inner_neg_left,neg_le_neg_iff]
        constructor <;> intro h <;> linarith
      · simp only [b',n',b,n,if_true]
        constructor <;> intro h <;> linarith
  simpa only [he] using convex_shift (hw n' b') (h^2-r^2)

#print axioms range_chart
#print axioms chart_isometry
#print axioms cutSlice_convex
end WallSlicing
