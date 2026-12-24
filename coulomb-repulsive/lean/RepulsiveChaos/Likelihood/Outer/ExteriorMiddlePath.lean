module
public import RepulsiveChaos.Likelihood.Outer.ExteriorMiddleIntegral

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

set_option maxHeartbeats 1500000 in
/-- Middle score integral on a single good prefix, with a genuinely
measurable common bad-time set. -/
theorem outer_middle_path_integral {δ σ T pad C c B γ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {N : ℕ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) (hB : 0 < B)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : TransportsReference T pad f φ)
    (haw : ∀ t ∈ Icc 0 T, averagingWindow T pad (avgTau δ N) t)
    {L : ℝ} (hL : 0 ≤ L) (hLN : L ≤ N)
    (hg : ∀ t ∈ Icc 0 T, ∀ z z', ‖middleGrad χ δ σ N f φ t z z'‖ ≤
        L*charge N*avgTau δ N/(radiusR δ N)^2)
    (hexp : (N:ℝ)^6*Real.exp (-likelihoodScale δ N) ≤ (N:ℝ)⁻¹)
    (Z : Config N)
    (hchain : ∀ t ∈ Icc 0 T, HasDerivAt (fun u => pairSum Finset.univ
        (primitiveP f φ (middleForce χ δ σ N) N (avgTau δ N) u) (particleFlow δ σ u Z))
        (-scoreSum f (middleForce χ δ σ N) t (particleFlow δ σ t Z) +
          pairSum Finset.univ (primitiveB f φ (middleForce χ δ σ N) N (avgTau δ N) t)
            (particleFlow δ σ t Z) + tripleForceError χ δ σ f φ t (particleFlow δ σ t Z)) t)
    (hz0 : particleFlow δ σ 0 Z ∉ middleBad δ σ γ χ f φ 0)
    (hvol : volume {t ∈ Icc 0 (stopTime δ σ T B f Z) |
      particleFlow δ σ t Z ∈ middleBad δ σ γ χ f φ t} ≤
        ENNReal.ofReal (Real.exp (-likelihoodScale δ N))) :
    ∀ t ∈ Icc 0 (stopTime δ σ T B f Z),
      IntegrableOn (fun u => scoreSum f (middleForce χ δ σ N) u (particleFlow δ σ u Z)) (Icc 0 t) volume ∧
      |∫ u in Icc 0 t, scoreSum f (middleForce χ δ σ N) u (particleFlow δ σ u Z)| ≤
        (2+3*T+8*(1+34*C))*likelihoodScale δ N*(N:ℝ)^(-γ) := by
  have hN1 : 1 ≤ N := by omega
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hn : (0:ℝ) < N := zero_lt_one.trans_le hn1
  let p := likelihoodScale δ N
  let τ := avgTau δ N
  let K := middleForce χ δ σ N
  let S := stopTime δ σ T B f Z
  let m := p*τ*(N:ℝ)^(-γ)
  let b := p*(N:ℝ)^(-γ)
  let M := (1+34*C)*(N:ℝ)^6
  let e := Real.exp (-p)
  have hC := hf.C_pos
  have hp1 : 1 ≤ p := (outer_a06_scales δ hδ hδ' hN).1
  have hp := zero_lt_one.trans_le hp1
  have hτ : 0 < τ := Real.rpow_pos_of_pos hn _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have he : 0 < e := Real.exp_pos _
  have hstop := (stopTime_facts δ σ T pad C c B hδ hδ' hσ hσ' hB hf N hN1).2.1 Z
  have hST : S ≤ T := hstop.2
  have hsub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hST
  have hK := outer_exterior_kernels hχ hN1 hδ hσ hσ' K (by simp [K])
  have hreg := outer_primitive_joint (K:=K) (τ:=τ) hf hφ hK.1 hK.2.1
    (by positivity : 0 ≤ 2*(N:ℝ)^2) hK.2.2 hτ (fun t ht => (haw t ht).2.1) N
  let Jf : ℝ × Config N → ℝ := fun q => scoreSum f K (tpClamp T q.1) q.2
  let Jw : ℝ × Config N → ℝ := fun q => pairSum Finset.univ (primitiveB f φ K N τ (tpClamp T q.1)) q.2
  let Je : ℝ × Config N → ℝ := fun q => tripleForceError χ δ σ f φ (tpClamp T q.1) q.2
  have hFjoint : Continuous Jf := outer_score_joint (K:=K) hf hK.1 hK.2.1 (by positivity : 0 ≤ 2*(N:ℝ)^2) hK.2.2 N
  have hEj : Measurable Je := outer_triple_joint (T:=T) (δ:=δ) (σ:=σ) (χ:=χ) (N:=N) hf hN1 hσ hσ' (outer_middleGrad_joint (T:=T) (δ:=δ) (σ:=σ) (χ:=χ) (N:=N) hreg.1)
  have hBj : Continuous Jw := outer_pairSum_joint (N:=N) (fun t => primitiveB f φ K N τ (tpClamp T t)) hreg.2
  have hAm := outer_middleBad_measurable (N:=N) (T:=T) (δ:=δ) (σ:=σ) (χ:=χ) (γ:=γ) hreg.1 hreg.2 hEj
  let P : ℝ → ℝ := fun u => pairSum Finset.univ (primitiveP f φ K N τ u) (particleFlow δ σ u Z)
  let F : ℝ → ℝ := fun u => scoreSum f K u (particleFlow δ σ u Z)
  let W : ℝ → ℝ := fun u => pairSum Finset.univ (primitiveB f φ K N τ u) (particleFlow δ σ u Z)
  let E' : ℝ → ℝ := fun u => tripleForceError χ δ σ f φ u (particleFlow δ σ u Z)
  let A : Set ℝ := {t ∈ Icc 0 S | particleFlow δ σ t Z ∈ middleBad δ σ γ χ f φ t}
  have hAeq : A = Icc 0 S ∩ (fun t => (t,particleFlow δ σ t Z)) ⁻¹'
      {q : ℝ × Config N | q.2 ∈ middleBad δ σ γ χ f φ (tpClamp T q.1)} := by
    ext u
    simp only [A,mem_setOf_eq,mem_inter_iff,mem_preimage]
    constructor <;> rintro ⟨hu,hq⟩ <;> exact ⟨hu,by simpa only [tpClamp_of_mem (hsub hu)] using hq⟩
  have hflow := particleFlow_facts (δ:=δ) hN1 hσ hσ'
  let Q : ℝ → ℝ × Config N := fun u => (u,particleFlow δ σ u Z)
  have hpath : Measurable Q :=
    measurable_id.prodMk (hflow.1.comp (measurable_id.prodMk measurable_const))
  have hA : MeasurableSet A := by rw [hAeq]; exact measurableSet_Icc.inter (hpath hAm)
  have hAs : A ⊆ Icc 0 S := fun u hu => hu.1
  have hcap (u : ℝ) (hu : u ∈ Icc 0 S) : |F u| ≤ M ∧ |W u| ≤ M ∧ |E' u| ≤ M := by
    have huT := hsub hu
    have hFc := outer_score_sum_cap (K:=K) hf hK.1 hK.2.1 (by positivity : 0 ≤ 2*(N:ℝ)^2)
      hK.2.2 (stop_padded hf huT) hN1 (particleFlow δ σ u Z)
    have hWc := outer_pair_sum_cap (primitiveB f φ K N τ u) (particleFlow δ σ u Z)
      (show 0 ≤ 8*C*(2*(N:ℝ)^2) by positivity)
      (outer_primitiveB_cap (K:=K) hf hφ hK.1 hK.2.1 (by positivity : 0 ≤ 2*(N:ℝ)^2)
        hK.2.2 (haw u huT) hN1)
    have hEc := outer_middle_triple_cap hf hN hδ hδ' hσ hσ' huT hL hLN (hg u huT) (particleFlow δ σ u Z)
    have hpow : (N:ℝ)^4 ≤ (N:ℝ)^6 := pow_le_pow_right₀ hn1 (by norm_num)
    have hbound : (N:ℝ)^2*(8*C*(2*(N:ℝ)^2)) ≤ M := by
      calc _ = 16*C*(N:ℝ)^4 := by ring
        _ ≤ 16*C*(N:ℝ)^6 := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ M := by dsimp [M]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine ⟨hFc.trans hbound,hWc.trans hbound,hEc.trans ?_⟩
    dsimp [M]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hFm : Measurable (Jf ∘ Q) := hFjoint.measurable.comp hpath
  have hWm : Measurable (Jw ∘ Q) := hBj.measurable.comp hpath
  have hEm : Measurable (Je ∘ Q) := hEj.comp hpath
  have hFI : IntegrableOn F (Icc 0 S) volume :=
    outer_integrable_on_cap (s:=S) (M:=M) F (Jf ∘ Q) hFm
      (fun u hu => by simp only [Jf,Q,F,Function.comp_def,tpClamp_of_mem (hsub hu)])
      (fun u hu => (hcap u hu).1)
  have hWI : IntegrableOn W (Icc 0 S) volume :=
    outer_integrable_on_cap (s:=S) (M:=M) W (Jw ∘ Q) hWm
      (fun u hu => by simp only [Jw,Q,W,Function.comp_def,tpClamp_of_mem (hsub hu)])
      (fun u hu => (hcap u hu).2.1)
  have hEI : IntegrableOn E' (Icc 0 S) volume :=
    outer_integrable_on_cap (s:=S) (M:=M) E' (Je ∘ Q) hEm
      (fun u hu => by simp only [Je,Q,E',Function.comp_def,tpClamp_of_mem (hsub hu)])
      (fun u hu => (hcap u hu).2.2)
  have hgood (u : ℝ) (hu : u ∈ Icc 0 S) (huA : u ∉ A) :
      |P u| ≤ m ∧ |W u| ≤ b ∧ |E' u| ≤ 2*b := by
    have hh : particleFlow δ σ u Z ∉ middleBad δ σ γ χ f φ u := fun hh => huA ⟨hu,hh⟩
    simp only [middleBad,mem_setOf_eq,not_or,not_lt] at hh
    exact ⟨hh.1,hh.2.1,by simpa only [b,mul_assoc] using hh.2.2⟩
  have hzero : |P 0| ≤ m := by
    simp only [middleBad,mem_setOf_eq,not_or,not_lt] at hz0
    exact hz0.1
  have hdet := outer_middle_integral_det (S:=S) (T:=T) hstop.1 hST hm hb hM he
    P F W E' A hA hAs hvol hFI hWI hEI (fun u hu => hchain u (hsub hu)) hcap hzero hgood
  intro t ht
  refine ⟨hFI.mono_set (Icc_subset_Icc_right ht.2), (hdet t ht).trans ?_⟩
  have hmb : m ≤ b := by
    dsimp [m,b]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le hτ1) (Real.rpow_nonneg hn.le _)
  have hpow : (N:ℝ)⁻¹ ≤ (N:ℝ)^(-γ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hpb : (N:ℝ)^(-γ) ≤ b := by dsimp [b]; exact le_mul_of_one_le_left (Real.rpow_nonneg hn.le _) hp1
  have hMe : M*e ≤ (1+34*C)*b := by
    dsimp [M,e,p]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hexp.trans (hpow.trans hpb)) (by positivity)
  calc _ ≤ 2*b+3*T*b+8*((1+34*C)*b) := by linarith only [hmb,hMe]
    _ = _ := by dsimp [b,p]; ring

end RepulsiveChaos
