module

public import RieszChaos.Proofs.CubeQuadratic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.StrongLaw
public import Mathlib.Tactic

@[expose] public section

namespace RieszChaos.Proofs
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false in
theorem scalar_hoeffding_product {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ)
    (f : Ω → ℝ) (hf : Measurable f) (R ε : ℝ) (hR : 0<R) (hε : 0≤ε)
    (hb : ∀ z, |f z|≤R) :
    (Measure.pi (fun _ : Fin k => μ))
      {X | ε < |∑ j : Fin k, (f (X j)-∫ z, f z ∂μ)|} ≤
      ENNReal.ofReal (2*Real.exp (-ε^2/(2*(k:ℝ)*R^2))) := by
  classical
  let P := Measure.pi (fun _ : Fin k => μ)
  let F := fun z => f z - ∫ z, f z ∂μ
  let X := fun j (w : Fin k → Ω) => F (w j)
  have hF : Measurable F := hf.sub_const _
  have hsub : HasSubgaussianMGF F ⟨R^2,sq_nonneg R⟩ μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := -R) (b := R) hf.aemeasurable
      (ae_of_all _ (fun z => abs_le.mp (hb z)))
    have he : (‖R - -R‖₊ / 2)^2 = (⟨R^2,sq_nonneg R⟩ : ℝ≥0) := by
      apply NNReal.eq
      change (‖R - -R‖ / 2)^2 = R^2
      rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤R- -R)]
      ring
    have h' : HasSubgaussianMGF F ((‖R - -R‖₊ / 2)^2) μ := h
    have h'' := congrArg (fun v : ℝ≥0 => HasSubgaussianMGF F v μ) he
    exact h'' ▸ h' 
  have hind : iIndepFun X P := iIndepFun_pi (fun _ => hF.aemeasurable)
  have hsubP (j : Fin k) : HasSubgaussianMGF (X j) ⟨R^2,sq_nonneg R⟩ P := by
    have H := measurePreserving_eval (μ := fun _ : Fin k => μ) j
    have hh : HasSubgaussianMGF F ⟨R^2,sq_nonneg R⟩ ((Measure.pi (fun _ : Fin k => μ)).map (Function.eval j)) := by rwa [H.map_eq]
    exact HasSubgaussianMGF.of_map (Y := Function.eval j) (X := F) H.measurable.aemeasurable hh
  have hs := HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ) (fun j _ => hsubP j)
  have hplus := hs.measure_ge_le hε
  have hminus := hs.neg.measure_ge_le hε
  have hden : 2 * (↑(∑ _ : Fin k, (⟨R^2,sq_nonneg R⟩ : ℝ≥0) : ℝ≥0) : ℝ) = 2*(k:ℝ)*R^2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]; change 2 * ((k:ℝ)*R^2) = _; ring
  have hplus' : P.real {w | ε ≤ ∑ j : Fin k, X j w} ≤ Real.exp (-ε^2/(2*(k:ℝ)*R^2)) := by
    convert hplus using 2 <;> congr 1 <;> exact hden.symm
  have hminus' : P.real {w | ε ≤ -(∑ j : Fin k, X j w)} ≤ Real.exp (-ε^2/(2*(k:ℝ)*R^2)) := by
    convert hminus using 2 <;> congr 1 <;> exact hden.symm

  have hup : P {w | ε ≤ ∑ j : Fin k, X j w} ≤ ENNReal.ofReal (Real.exp (-ε^2/(2*(k:ℝ)*R^2))) := by
    rw [←ofReal_measureReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hplus'
  have hdown : P {w | ε ≤ -(∑ j : Fin k, X j w)} ≤ ENNReal.ofReal (Real.exp (-ε^2/(2*(k:ℝ)*R^2))) := by
    rw [←ofReal_measureReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hminus'
  have hset : {w : Fin k → Ω | ε < |∑ j : Fin k, X j w|} ⊆
      {w | ε ≤ ∑ j : Fin k, X j w} ∪ {w | ε ≤ -(∑ j : Fin k, X j w)} := by
    intro w hw
    change ε < |∑ j : Fin k, X j w| at hw
    rw [lt_abs] at hw
    rcases hw with h|h
    · exact Or.inl h.le
    · exact Or.inr h.le
  calc
    _ ≤ P ({w | ε ≤ ∑ j : Fin k, X j w} ∪ {w | ε ≤ -(∑ j : Fin k, X j w)}) := measure_mono hset
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add hup hdown
    _ = _ := by rw [←ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; ring_nf


theorem matrix_norm_entry_bound {ell : ℕ} (A : Matrix (Fin ell) (Fin ell) ℝ)
    (r : ℝ) (hr : 0≤r) (hA : ∀ i j, |A i j|≤r) : ‖A‖ ≤ (ell:ℝ)*r := by
  have hel : (@norm (Matrix (Fin ell) (Fin ell) ℝ) Matrix.normedAddCommGroup.toNorm A) ≤ r := by
    exact (Matrix.norm_le_iff hr).mpr hA
  calc
    _ ≤ Real.sqrt ((Fintype.card (Fin ell):ℝ)*Fintype.card (Fin ell)) *
      (@norm (Matrix (Fin ell) (Fin ell) ℝ) Matrix.normedAddCommGroup.toNorm A) := Matrix.l2_opNorm_le_sqrt_card_mul_norm A
    _ = (ell:ℝ)*(@norm (Matrix (Fin ell) (Fin ell) ℝ) Matrix.normedAddCommGroup.toNorm A) := by simp [←pow_two,Real.sqrt_sq (Nat.cast_nonneg ell)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hel (by positivity)

theorem linear_norm_entry_bound {ell : ℕ} (L : Euc ell →L[ℝ] ℝ)
    (r : ℝ) (hr : 0≤r) (h : ∀ i : Fin ell, |L (EuclideanSpace.single i 1)|≤r) :
    ‖L‖ ≤ (ell:ℝ)*r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hu : (∑ i : Fin ell, x i • (EuclideanSpace.single i 1 : Euc ell)) = x := by
    simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin ell) ℝ).sum_repr x
  rw [←hu,map_sum]
  calc
    ‖∑ i : Fin ell, L (x i • EuclideanSpace.single i 1)‖ ≤
      ∑ i : Fin ell, ‖L (x i • EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin ell, ‖x‖*r := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      gcongr
      · exact PiLp.norm_apply_le x i
      · exact h i
    _ = _ := by rw [hu]; simp; ring

/-- Common concentration estimate for all first and second derivative coordinates.
Uniform over product length k≤N and dimension ℓ≤C m⁶. -/
theorem hoeffding_array {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C Cstar : ℝ) (hC : 0<C) (hCs : 0<Cstar)
    (N k m ell : ℕ) (hN : 0<N) (hk : 0<k) (hkN : k≤N) (hm : 2≤m)
    (hell : (ell:ℝ)≤C*(m:ℝ)^6)
    (score : Fin ell → Ω → ℝ) (hess : Fin ell → Fin ell → Ω → ℝ)
    (hscore : ∀ i, Measurable (score i)) (hhess : ∀ i j, Measurable (hess i j))
    (bscore : ∀ i z, |score i z|≤Cstar*(m:ℝ)^18)
    (bhess : ∀ i j z, |hess i j z|≤Cstar*(m:ℝ)^18)
    (G : (Fin k → Ω) → Euc ell →L[ℝ] ℝ)
    (H : (Fin k → Ω) → Matrix (Fin ell) (Fin ell) ℝ)
    (hG : ∀ X i, G X (EuclideanSpace.single i 1) =
      ∑ j : Fin k, (score i (X j)-∫ z, score i z ∂μ))
    (hH : ∀ X i j, H X i j =
      ∑ a : Fin k, (hess i j (X a)-∫ z, hess i j z ∂μ)) :
    (Measure.pi (fun _ : Fin k => μ)) {X | (N:ℝ)^((51:ℝ)/100) < ‖G X‖+‖H X‖} ≤
      ENNReal.ofReal (4*(ell:ℝ)^2*Real.exp (-(1/(8*C^2*Cstar^2))*(N:ℝ)^((1:ℝ)/50)/(m:ℝ)^48)) := by
  classical
  by_cases he : ell=0
  · subst ell
    have heG (X : Fin k → Ω) : G X=0 := by ext u; have : u=0 := Subsingleton.elim _ _; simp [this]
    have heH (X : Fin k → Ω) : H X=0 := Subsingleton.elim _ _
    have hevent : {X | (N:ℝ)^((51:ℝ)/100) < ‖G X‖+‖H X‖} = ∅ := by ext X; simp [heG,heH,not_lt.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    rw [hevent,measure_empty]; positivity
  let P := Measure.pi (fun _ : Fin k => μ)
  have hepos : 0<(ell:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
  let ε := (N:ℝ)^((51:ℝ)/100)/(2*(ell:ℝ))
  let R := Cstar*(m:ℝ)^18
  have hε : 0≤ε := by positivity
  have hR : 0<R := by positivity
  let ES := fun i : Fin ell => {X : Fin k → Ω | ε < |G X (EuclideanSpace.single i 1)|}
  let EH := fun ij : Fin ell × Fin ell => {X : Fin k → Ω | ε < |H X ij.1 ij.2|}
  have hS (i : Fin ell) : P (ES i) ≤ ENNReal.ofReal (2*Real.exp (-ε^2/(2*(k:ℝ)*R^2))) := by
    simpa only [ES,hG] using scalar_hoeffding_product μ k (score i) (hscore i) R ε hR hε (bscore i)
  have hH' (ij : Fin ell × Fin ell) : P (EH ij) ≤ ENNReal.ofReal (2*Real.exp (-ε^2/(2*(k:ℝ)*R^2))) := by
    simpa only [EH,hH] using scalar_hoeffding_product μ k (hess ij.1 ij.2) (hhess _ _) R ε hR hε (bhess _ _)
  have hset : {X | (N:ℝ)^((51:ℝ)/100) < ‖G X‖+‖H X‖} ⊆
      (⋃ i, ES i) ∪ (⋃ ij, EH ij) := by
    intro X hX
    by_contra hh
    have hs : ∀ i, |G X (EuclideanSpace.single i 1)| ≤ ε := by
      intro i; apply le_of_not_gt; intro hi
      exact hh (Or.inl (mem_iUnion.mpr ⟨i,hi⟩))
    have ht : ∀ i j, |H X i j|≤ε := by
      intro i j; apply le_of_not_gt; intro hi
      exact hh (Or.inr (mem_iUnion.mpr ⟨(i,j),hi⟩))
    have h1 := linear_norm_entry_bound (G X) ε hε hs
    have h2 := matrix_norm_entry_bound (H X) ε hε ht
    have heq : 2*(ell:ℝ)*ε = (N:ℝ)^((51:ℝ)/100) := by dsimp [ε]; field_simp
    change (N:ℝ)^((51:ℝ)/100)< ‖G X‖+‖H X‖ at hX
    linarith
  have hexp : -ε^2/(2*(k:ℝ)*R^2) ≤ -(1/(8*C^2*Cstar^2))*(N:ℝ)^((1:ℝ)/50)/(m:ℝ)^48 := by
    have hmpos : 0<(m:ℝ) := by positivity
    have hnpos : 0<(N:ℝ) := by positivity
    have hkpos : 0<(k:ℝ) := by positivity
    have hk_le : (k:ℝ)≤N := by exact_mod_cast hkN
    have hNpow : ((N:ℝ)^((51:ℝ)/100))^2 = (N:ℝ)^((1:ℝ)/50)*(N:ℝ) := by
      calc
        _ = (N:ℝ)^((51:ℝ)/100+(51:ℝ)/100) := by rw [Real.rpow_add hnpos]; ring
        _ = _ := by rw [show (51:ℝ)/100+51/100=1/50+1 by norm_num, Real.rpow_add hnpos,Real.rpow_one]
    dsimp [ε,R]
    rw [div_pow,hNpow]
    have hden : (2*(ell:ℝ))^2*(2*(k:ℝ)*(Cstar*(m:ℝ)^18)^2) ≤
        (8*C^2*Cstar^2)*(N:ℝ)*(m:ℝ)^48 := by
      calc
        _ ≤ (2*(C*(m:ℝ)^6))^2*(2*(N:ℝ)*(Cstar*(m:ℝ)^18)^2) := by gcongr
        _ = _ := by ring
    rw [←neg_div,div_div]
    have hh1 : 0 < (2*(ell:ℝ))^2*(2*(k:ℝ)*(Cstar*(m:ℝ)^18)^2) := by positivity
    have hh2 : 0 < (8*C^2*Cstar^2)*(N:ℝ)*(m:ℝ)^48 := by positivity
    have hfrac := div_le_div_of_nonneg_left (show 0≤(N:ℝ)^((1:ℝ)/50)*(N:ℝ) by positivity) hh1 hden
    have hratio : (N:ℝ)^((1:ℝ)/50)*(N:ℝ)/((8*C^2*Cstar^2)*(N:ℝ)*(m:ℝ)^48) =
        1/(8*C^2*Cstar^2)*(N:ℝ)^((1:ℝ)/50)/(m:ℝ)^48 := by field_simp
    rw [hratio] at hfrac
    simpa only [neg_div,neg_mul] using neg_le_neg hfrac
  let B := 2*Real.exp (-(1/(8*C^2*Cstar^2))*(N:ℝ)^((1:ℝ)/50)/(m:ℝ)^48)
  have hB : 0≤B := by positivity
  have hbound : ENNReal.ofReal (2*Real.exp (-ε^2/(2*(k:ℝ)*R^2))) ≤ ENNReal.ofReal B := by
    apply ENNReal.ofReal_le_ofReal
    dsimp [B]; gcongr
  calc
    _ ≤ P ((⋃ i, ES i) ∪ (⋃ ij, EH ij)) := measure_mono hset
    _ ≤ P (⋃ i, ES i) + P (⋃ ij, EH ij) := measure_union_le _ _
    _ ≤ (∑ i, P (ES i)) + (∑ ij, P (EH ij)) := add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _)
    _ ≤ (∑ _i : Fin ell, ENNReal.ofReal B)+(∑ _ij : Fin ell × Fin ell, ENNReal.ofReal B) := by gcongr with i _ ij _; exact (hS i).trans hbound; exact (hH' ij).trans hbound
    _ = ENNReal.ofReal (((ell:ℝ)+(ell:ℝ)^2)*B) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_prod,nsmul_eq_mul]
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
      push_cast; congr 1; ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have he1 : (1:ℝ)≤ell := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
      dsimp [B]
      have ht := mul_nonneg (sub_nonneg.mpr he1) (show 0≤(ell:ℝ) by positivity)
      have ht' := mul_nonneg ht (Real.exp_pos (-(1/(8*C^2*Cstar^2))*(N:ℝ)^((1:ℝ)/50)/(m:ℝ)^48)).le
      nlinarith only [ht']

end RieszChaos.Proofs
