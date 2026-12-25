module
public import ChaosF.Section4.StepDefs
public import ChaosF.Section4.Proofs.FarRowMean
public import ChaosF.Section4.Proofs.FarRowTail
public import RepulsiveChaos.Restart.Pure.Canon

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem far_row_proof (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ d ∈ Ioc (0 : ℝ) 1, likelihoodScale N * charge N ≤ d ^ 2 →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G, ∀ i, ∑ j ∈ Finset.univ.erase i, charge N / max d ‖(Z i).1 - (Z j).1‖ ^ 2 ≤ C := by
  classical
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1,one_pos,0,fun f hf => (hCf hf.C_pos).elim⟩
  let M := coarseMassK Cf cf
  have hM : 0 ≤ M := coarseMassK_nonneg Cf cf hCf.le
  let K := 64*M+1
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨N₀,hN₀⟩ := RepulsiveChaos.polylog_le_rpow (100315*eta) 1 (by norm_num [eta]) 1 one_pos.le
  refine ⟨a+1+2*K,by positivity,N₀,?_⟩
  intro f hf N hN hN2 t ht d hd hpd
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
  let μ := RepulsiveChaos.markLaw f t
  have ht' := RepulsiveChaos.stop_padded hf.toRepulsive ht
  letI : IsProbabilityMeasure μ := (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht').1
  let Y := fun x z : Phase => charge (n+1)/max d ‖x.1-z.1‖^2
  let b := charge (n+1)/d^2
  let B := charge (n+1)*K
  have hn : (0:ℝ) < n+1 := by positivity
  have hq : 0 < charge (n+1) := by unfold charge; positivity
  have hb : 0 < b := div_pos hq (sq_pos_of_pos hd.1)
  have hB : 0 ≤ B := by unfold B; positivity
  have hYm : Measurable (Function.uncurry Y) := by
    unfold Function.uncurry Y
    fun_prop
  have h0 (x z : Phase) : 0 ≤ Y x z := by unfold Y; positivity
  have h1 (x z : Phase) : Y x z ≤ b := by
    unfold Y b
    exact div_le_div_of_nonneg_left hq.le (sq_pos_of_pos hd.1) (pow_le_pow_left₀ hd.1.le (le_max_left _ _) _)
  have hmean (x : Phase) : ∫ z,Y x z ∂μ ≤ B := by
    have hmn := far_row_mean μ (fun z : Phase => ‖x.1-z.1‖) (measurable_const.sub measurable_fst).norm
      (fun z => norm_nonneg _) d M hd.1 hd.2 hM (fun l hl =>
        RepulsiveChaos.repulsive_position_mass hf.toRepulsive ht' x.1 l hl)
    have hi : Integrable (Y x) μ := Integrable.of_bound (hYm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable b
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (h0 x z)]; exact h1 x z)
    have hh : (∫⁻ z, ENNReal.ofReal (Y x z) ∂μ) ≤ ENNReal.ofReal B := by
      simp only [Y,div_eq_mul_inv]
      rw [show (fun z : Phase => ENNReal.ofReal (charge (n+1) * (max d ‖x.1-z.1‖^2)⁻¹)) =
        fun z => ENNReal.ofReal (charge (n+1))*ENNReal.ofReal ((max d ‖x.1-z.1‖^2)⁻¹) by funext z; rw [ENNReal.ofReal_mul hq.le]]
      rw [lintegral_const_mul _ (by fun_prop)]
      calc
        _ ≤ ENNReal.ofReal (charge (n+1))*ENNReal.ofReal (64*M+1) := by gcongr
        _ = _ := by unfold B K; rw [ENNReal.ofReal_mul hq.le]
    rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (h0 x))] at hh
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hh
  let u := (a+1)*likelihoodScale (n+1)
  obtain ⟨G,hG,hGc,hrows⟩ := far_all_rows μ n Y hYm b B hb hB h0 h1 hmean u
  have hp : 0 < likelihoodScale (n+1) := by unfold likelihoodScale; positivity
  have hlog : Real.log ((n+1:ℕ):ℝ) ≤ likelihoodScale (n+1) := by
    have hh := hN₀ (n+1) hN
    simp only [one_mul,pow_one] at hh
    have hle : Real.log ((n+1:ℕ):ℝ) ≤ RepulsiveChaos.logScale (n+1) := by
      unfold RepulsiveChaos.logScale
      apply Real.log_le_log (by positivity)
      push_cast; linarith
    exact hle.trans hh
  have hExpN : ((n+1:ℕ):ℝ) ≤ Real.exp (likelihoodScale (n+1)) :=
    by rw [←Real.exp_log (show (0:ℝ) < (n+1:ℕ) by positivity)]; exact Real.exp_le_exp.mpr hlog
  have hb' : b*likelihoodScale (n+1) ≤ 1 := by
    unfold b
    rw [div_mul_eq_mul_div,div_le_one (sq_pos_of_pos hd.1)]
    rwa [mul_comm]
  have hNq : (n:ℝ)*charge (n+1) ≤ 1 := by
    unfold charge
    push_cast
    rw [←div_eq_mul_inv,div_le_one (by positivity)]
    linarith
  refine ⟨G,⟨hG,?_⟩,?_⟩
  · refine hGc.trans ?_
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [one_mul]
    calc
      _ ≤ Real.exp (likelihoodScale (n+1))*Real.exp (-u) := mul_le_mul_of_nonneg_right hExpN (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add]; congr 1; unfold u; ring
  · intro Z hZ i
    refine (hrows Z hZ i).le.trans ?_
    have hbu : b*u ≤ a+1 := by
      unfold u
      calc
        _ = (a+1)*(b*likelihoodScale (n+1)) := by ring
        _ ≤ (a+1)*1 := mul_le_mul_of_nonneg_left hb' (by positivity)
        _ = _ := by ring
    have hNB : (n:ℝ)*B ≤ K := by
      unfold B
      rw [←mul_assoc]
      exact mul_le_of_le_one_left hK.le hNq
    linarith
end ChaosF.Proofs
