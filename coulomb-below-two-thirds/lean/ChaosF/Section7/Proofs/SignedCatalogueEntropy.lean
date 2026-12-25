module
public import ChaosF.Section7.Proofs.SignedTestCatalogue

@[expose] public section
namespace ChaosF.S7
open scoped ENNReal

/-- Counting small subfamilies costs their cardinality times the
logarithm of the catalogue size. The bound also covers (p=0). -/
theorem signed_catalogue_entropy {ι : Type*} (tests : Finset ι) (p : ℕ) :
    open Classical in
    ((tests.powerset.filter fun E => E.card≤p).card:ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp ((p:ℝ)*(1+Real.log ((tests.card:ℝ)+1)))) := by
  classical
  have hcard := signed_union_catalogue tests p
  have h : ((tests.powerset.filter fun E => E.card≤p).card:ℝ) ≤
      ((p:ℝ)+1)*((tests.card:ℝ)+1)^p := by exact_mod_cast hcard
  have hsize : 0<(tests.card:ℝ)+1 := by positivity
  have hz : (p:ℝ)+1 ≤ Real.exp (p:ℝ) := by linarith [Real.add_one_le_exp (p:ℝ)]
  have he : ((tests.card:ℝ)+1)^p = Real.exp ((p:ℝ)*Real.log ((tests.card:ℝ)+1)) := by
    rw [Real.exp_nat_mul,Real.exp_log hsize]
  rw [←ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  refine h.trans ((mul_le_mul_of_nonneg_right hz (by positivity)).trans_eq ?_)
  rw [he,←Real.exp_add]
  congr 1
  ring

/-- Discarding a finite bad-event catalogue preserves an exponential
bound whenever the per-test exponent pays its entropy. -/
theorem signed_entropy_times_tail (c : ℝ≥0∞) (a h t : ℝ)
    (hc : c ≤ ENNReal.ofReal (Real.exp h)) (ht : a+h ≤ t) :
    c*ENNReal.ofReal (Real.exp (-t)) ≤ ENNReal.ofReal (Real.exp (-a)) := by
  refine le_trans (b := ENNReal.ofReal (Real.exp h)*ENNReal.ofReal (Real.exp (-t))) (by gcongr) ?_
  rw [←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

end ChaosF.S7
