module
public import ChaosF.Section7.Proofs.SignedCutCatalogueTail
public import ChaosF.Section7.Proofs.SignedOuterLikelihoodScales

@[expose] public section
namespace ChaosF.S7
open S6
open scoped ENNReal

/-- Numerical union bound for the adaptive near event, using exactly
the survivor lists and the product of the prescribed tube catalogues. -/
theorem signed_adaptive_near_probability {N : ℕ} {ι : Type*}
    (I : Finset ι) (tests : Finset Phase) (pc ps n : ℕ) (t a : ℝ) (L : Restart N)
    (hL : L.Outer) (hN : 1 ≤ N) (ha : 0 ≤ a)
    (hn : (a+1)*pPlus L.I.h N+Real.log (1+I.card)+(pc:ℝ)*(1+Real.log ((tests.card:ℝ)+1)) ≤ n)
    (ht : (a+1)*pPlus L.I.h N+(ps:ℝ)*(1+Real.log ((N:ℝ)+1))+
      (I.card:ℝ)*((pc:ℝ)*(1+Real.log ((tests.card:ℝ)+1)))+Real.log 3+4*logScale N ≤ t) :
    open Classical in
    let Cc := ↥(tests.powerset.filter fun Q => Q.card≤pc)
    let Cs := ↥((Finset.univ : Finset (Fin N)).powerset.filter fun Q => Q.card≤ps)
    let δ := ENNReal.ofReal (((N:ℝ)^4)⁻¹)
    (1+(I.card:ℝ≥0∞)*(Fintype.card Cc:ℝ≥0∞))*ENNReal.ofReal (Real.exp (-(n:ℝ)))+
      (Fintype.card Cs:ℝ≥0∞)*(Fintype.card (I → Cc):ℝ≥0∞)*
        (3*(ENNReal.ofReal (Real.exp (-t))/δ)) ≤
      ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
  classical
  let Cc := ↥(tests.powerset.filter fun Q => Q.card≤pc)
  let Cs := ↥((Finset.univ : Finset (Fin N)).powerset.filter fun Q => Q.card≤ps)
  let H := (pc:ℝ)*(1+Real.log ((tests.card:ℝ)+1))
  let Hs := (ps:ℝ)*(1+Real.log ((N:ℝ)+1))
  let J := (I.card:ℝ)
  let P := pPlus L.I.h N
  let T := likelihoodScale N
  let δ := ((N:ℝ)^4)⁻¹
  have hn₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hδ : 0<δ := by unfold δ; positivity
  have hT : 1 ≤ T := (signed_outer_likelihood_le_pPlus L hL hN).1
  have hTP : T ≤ P := (signed_outer_likelihood_le_pPlus L hL hN).2
  have hC : (Fintype.card Cc:ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp H) := by
    simpa only [Cc,Fintype.card_coe,H] using signed_catalogue_entropy tests pc
  have hH : 0≤H := by
    unfold H
    have hh : 0≤Real.log ((tests.card:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) tests.card])
    positivity
  have hJ : 0≤J := by unfold J; positivity
  have h1 : 1≤ENNReal.ofReal (Real.exp H) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr hH)
  have hcoef : 1+(I.card:ℝ≥0∞)*(Fintype.card Cc:ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (Real.log (1+J)+H)) := by
    rw [Real.exp_add,Real.exp_log (by positivity),ENNReal.ofReal_mul (by positivity : 0≤1+J),ENNReal.ofReal_add zero_le_one hJ]
    simp only [ENNReal.ofReal_one,J,ENNReal.ofReal_natCast,add_mul,one_mul]
    exact add_le_add h1 (by gcongr)
  have hfirst := signed_entropy_times_tail _ ((a+1)*P) (Real.log (1+J)+H) n hcoef (by linarith)
  have hlog : Real.log (N:ℝ)≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    rw [Real.log_mul (by norm_num) hn₀.ne']
    linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have hδlog : -Real.log δ ≤ 4*logScale N := by
    unfold δ
    rw [Real.log_inv,neg_neg,Real.log_pow]
    norm_num
    linarith
  have hSecond := signed_three_cost_catalogue_tail _ (Hs+J*H) ((a+1)*P) t δ hδ
    (signed_cut_catalogue_entropy (N:=N) I tests pc ps) (by linarith)
  have hA : 0≤a+1 := by linarith
  have hgain : a*T+1≤(a+1)*P := by
    linarith [mul_le_mul_of_nonneg_left hTP hA]
  have hExp : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  change _+_ ≤ ENNReal.ofReal (Real.exp (-a*T))
  refine (add_le_add hfirst hSecond).trans ?_
  rw [←ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [←two_mul]
  calc
    _ ≤ Real.exp 1*Real.exp (-((a+1)*P)) := mul_le_mul_of_nonneg_right hExp (Real.exp_nonneg _)
    _ = Real.exp (1-(a+1)*P) := by rw [←Real.exp_add]; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end ChaosF.S7
