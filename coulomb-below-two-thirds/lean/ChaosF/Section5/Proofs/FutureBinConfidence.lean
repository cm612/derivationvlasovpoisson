module
public import ChaosF.Section5.Proofs.FutureInternalHit
public import ChaosF.Section5.Proofs.FutureTestedEndpoint

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open scoped ENNReal

/-- A bin event with four exceptional pieces at confidence n is
strong enough for the polynomial union over bins. -/
theorem future_bin_confidence (a : ℝ) (ha : 0<a) (N : ℕ) (hN : 2≤N) :
    ∃ n : ℕ,1≤n ∧ (n:ℝ)≤(a+4)*likelihoodScale N ∧
      4*ENNReal.ofReal (Real.exp (-(n:ℝ)))≤ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)) := by
  let p := likelihoodScale N
  have hp : 1≤p := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  let n := ⌈(a+3)*p⌉₊
  have hn : (a+3)*p≤(n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ)≤(a+4)*p := by
    have h := Nat.ceil_lt_add_one (show 0≤(a+3)*p by positivity)
    unfold n; linarith
  have hn1 : 1≤n := by
    by_contra! h
    have hz : n=0 := by omega
    rw [hz,Nat.cast_zero] at hn
    nlinarith only [hn,hp,ha,mul_nonneg ha.le (sub_nonneg.mpr hp)]
  refine ⟨n,hn1,hn',?_⟩
  have he : Real.exp (-(n:ℝ))≤Real.exp (-(a+3)*p) := Real.exp_le_exp.mpr (by linarith)
  have h4 : (4:ℝ)≤Real.exp (2*p) := by
    have h := Real.add_one_le_exp p
    have h' : 2≤Real.exp p := by linarith
    rw [two_mul,Real.exp_add]
    exact (show (4:ℝ)≤Real.exp p*Real.exp p by nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h')])
  have hc : 4*Real.exp (-(a+3)*p)≤Real.exp (-(a+1)*p) := by
    rw [show -(a+3)*p= -(a+1)*p + -(2*p) by ring,Real.exp_add,Real.exp_neg]
    calc
      _ = (4/Real.exp (2*p))*Real.exp (-(a+1)*p) := by ring
      _ ≤ _ := mul_le_of_le_one_left (Real.exp_nonneg _) ((div_le_one (Real.exp_pos _)).2 h4)
  calc
    _ ≤ 4*ENNReal.ofReal (Real.exp (-(a+3)*p)) := by gcongr
    _ = ENNReal.ofReal (4*Real.exp (-(a+3)*p)) := by rw [show (4:ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hc

/-- A finite family of endpoint events with one unit of confidence
slack has a single simultaneous endpoint event. -/
theorem future_bin_union {N : ℕ} {ι : Type} [Fintype ι] (μ : Measure (Config N)) (a : ℝ) (k : ℕ)
    (hcard : (Fintype.card ι:ℝ)≤(N:ℝ)^k) (hpaid : (N:ℝ)^k≤Real.exp (likelihoodScale N))
    (G : ι→Set (Config N)) (hG : ∀ i,SampleGood (a+1) 1 μ (G i)) :
    SampleGood a 1 μ (⋂ i,G i) := by
  refine ⟨MeasurableSet.iInter fun i=>(hG i).1,?_⟩
  rw [compl_iInter]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (sum_le_sum fun i _=>(hG i).2).trans ?_
  simp only [one_mul]
  rw [sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (likelihoodScale N)*Real.exp (-(a+1)*likelihoodScale N) :=
      mul_le_mul_of_nonneg_right (hcard.trans hpaid) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
end ChaosF.Proofs
