module
public import ChaosF.Section5.Proofs.CanonListDet
public import ChaosF.Section5.Proofs.CanonListAbsorb
public import ChaosF.Section5.Proofs.AvgSums

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos
open scoped ENNReal

/-- Confidence decrement for intersecting two product-law tests. -/
lemma canon_inter_good {N : ℕ} (hN : 2≤N) (a : ℝ) (μ : Measure (Config N)) (G H : Set (Config N))
    (hG : SampleGood (a+1) 1 μ G) (hH : SampleGood (a+1) 1 μ H) :
    SampleGood a 1 μ (G∩H) := by
  refine ⟨hG.1.inter hH.1,?_⟩
  rw [compl_inter]
  refine (measure_union_le _ _).trans ((add_le_add hG.2 hH.2).trans ?_)
  simp only [one_mul]
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  let p := likelihoodScale N
  have hp : 1≤p := by unfold p likelihoodScale; exact Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have he : 2≤Real.exp p := by linarith [Real.add_one_le_exp p]
  have heq : Real.exp (-(a+1)*p)*Real.exp p=Real.exp (-a*p) := by rw [← Real.exp_add]; congr 1; ring
  exact (by nlinarith [mul_le_mul_of_nonneg_left he (Real.exp_pos (-(a+1)*p)).le] :
      Real.exp (-(a+1)*p)+Real.exp (-(a+1)*p)≤Real.exp (-(a+1)*p)*Real.exp p).trans_eq heq

/-- A uniform enlargement of both original omission budgets. -/
theorem canon_budget_union {N : ℕ} (hN : 2≤N) (C C' : ℝ) (m m' : ℕ) (hC : 0≤C)
    (D S : Finset (Fin N))
    (hD : (D.card:ℝ)≤C*logScale N^m*likelihoodScale N)
    (hS : (Sᶜ.card:ℝ)≤C'*logScale N^m'*pPlus (scH N) N) :
    ((D∪Sᶜ).card:ℝ)≤(C+max 0 C')*logScale N^(max m m')*pPlus (scH N) N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hL : 1≤logScale N := mid_logScale_one_le N hN
  have hhc : 0<hc (scH N) N := by rw [canon_hc_exact N hN]; positivity
  have hp' : likelihoodScale N≤pPlus (scH N) N := by
    unfold pPlus muPlus
    exact le_mul_of_one_le_right hp.le (by linarith [div_nonneg (show 0≤scH N by unfold scH powScale; positivity) hhc.le])
  have hp₀ := hp.le.trans hp'
  have hm : logScale N^m≤logScale N^(max m m') := pow_le_pow_right₀ hL (le_max_left _ _)
  have hm' : logScale N^m'≤logScale N^(max m m') := pow_le_pow_right₀ hL (le_max_right _ _)
  have hD' := hD.trans (mul_le_mul (mul_le_mul_of_nonneg_left hm hC) hp' hp.le (by positivity))
  have hS' := hS.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) hm' (by positivity) (le_max_left _ _)) hp₀)
  have hcard : ((D∪Sᶜ).card:ℝ)≤(D.card:ℝ)+Sᶜ.card := by exact_mod_cast Finset.card_union_le D Sᶜ
  exact hcard.trans ((add_le_add hD' hS').trans_eq (by ring))

lemma canon_budget_self {N : ℕ} (hN : 2≤N) (C C' : ℝ) (m m' : ℕ) (hC : 0≤C)
    (D : Finset (Fin N)) (hD : (D.card:ℝ)≤C*logScale N^m*likelihoodScale N) :
    (D.card:ℝ)≤(C+max 0 C')*logScale N^(max m m')*pPlus (scH N) N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hL : 1≤logScale N := mid_logScale_one_le N hN
  have hhc : 0<hc (scH N) N := by rw [canon_hc_exact N hN]; positivity
  have hp' : likelihoodScale N≤pPlus (scH N) N := by
    unfold pPlus muPlus
    exact le_mul_of_one_le_right hp.le (by linarith [div_nonneg (show 0≤scH N by unfold scH powScale; positivity) hhc.le])
  exact hD.trans (mul_le_mul (mul_le_mul (le_add_of_nonneg_right (le_max_left _ _)) (pow_le_pow_right₀ hL (le_max_left _ _))
    (by positivity) (by positivity)) hp' hp.le (by positivity))

end ChaosF.Proofs
