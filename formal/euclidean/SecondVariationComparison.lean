import VolumeDescent
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The comparison step between a finite wall-variation identity and descent.
The variation identity and the geometric identification of its walls are
explicit hypotheses of this module. -/
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace SecondVariationComparison
open VolumeDescent

theorem convex_second_nonnegative {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (h : ℝ) :
    0 ≤ difference f h := by
  have hh := hf.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (2*h))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, show (1/2:ℝ) * (2*h) = h by ring] at hh
  unfold difference
  linarith

theorem monotone_of_flux {J : Type*} [Fintype J] (F : ℝ → ℝ → ℝ)
    (w : ℝ → J → ℝ) (A : ℝ → J → ℝ → ℝ)
    (hc : ∀ s, 0 ≤ s → ContinuousOn (fun t => F t s) (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, ∀ s, 0 ≤ s →
      HasDerivAt (fun u => F u s) (∑ j, w t j * A t j s) t)
    (hw : ∀ t ∈ Ioo (0:ℝ) 1, ∀ j, 0 ≤ w t j)
    (ha : ∀ t ∈ Ioo (0:ℝ) 1, ∀ j, ConvexOn ℝ univ (A t j))
    {h : ℝ} (hh : 0 ≤ h) :
    difference (F 0) h ≤ difference (F 1) h := by
  let speed := fun t => ∑ j, w t j * difference (A t j) h
  have cont : ContinuousOn (fun t => difference (F t) h) (Icc 0 1) :=
    ((hc _ (by linarith)).sub (continuousOn_const.mul (hc _ hh))).add (hc _ le_rfl)
  have derivAt (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun u => difference (F u) h) (speed t) t := by
    have step := ((hd t ht (2*h) (by linarith)).sub ((hd t ht h hh).const_mul 2)).add (hd t ht 0 le_rfl)
    convert step using 1
    dsimp [speed, difference]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hm : MonotoneOn (fun t => difference (F t) h) (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := speed) (convex_Icc 0 1) cont
    · intro t ht
      exact (derivAt t (by simpa using ht)).hasDerivWithinAt
    · intro t ht
      have hi : t ∈ Ioo (0:ℝ) 1 := by simpa using ht
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (hw t hi j) (convex_second_nonnegative (ha t hi j) h))
  exact hm (by constructor <;> norm_num) (by constructor <;> norm_num) zero_le_one

#print axioms convex_second_nonnegative
#print axioms monotone_of_flux
end SecondVariationComparison
