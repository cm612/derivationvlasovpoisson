module
public import ChaosF.Section6.Proofs.InitialCoarseTail
public import ChaosF.Section6.Proofs.InitialFinalScales
public import ChaosF.Section6.Proofs.CoarseTests
public import ChaosF.Section6.Proofs.CanonShift
public import ChaosF.Section6.Proofs.OffsetsToProduct

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
/-- Initial canonical predictor sum, conditional only on the exact
signed matching theorem. The frozen statement itself needs no extra
hypothesis once matching_sum is integrated. -/
theorem initial_sum_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A)
    (H : InitialMatchingInput P Bs T pad Cf cf (A+4)) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ →
      SampleGood a 1 (productLaw F.E.f s N) {Z | |F.Pi s Z (fun _ => 0) (Icc t₁ t₂) (F.canon s Z A m₁)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N)} := by
  classical
  by_cases hpad : 0 < pad
  swap
  · exact ⟨0,fun m₁ hm₁ a ha => ⟨1,one_pos,0,fun F N s hN h => (hpad h.env.data.pad_pos).elim⟩⟩
  obtain ⟨m₀,hcoarse⟩ := coarse_tests_proof P hP Bs T pad Cf cf (A+4) (by linarith)
  refine ⟨m₀,?_⟩
  intro m₁ hm₁ a ha
  let d : ℕ := (m₁+1)^2
  let a' := a+2
  let a'' := a'+2*(d:ℝ)
  have ha' : 0 < a' := by unfold a'; positivity
  have ha'' : 0 < a'' := by unfold a''; positivity
  obtain ⟨L,hL,m,N₁,hct⟩ := hcoarse m₁ hm₁ a' ha'
  obtain ⟨c,C,K,hc,hC,hK,N₂,hctail⟩ := initial_coarse_tail P hP Bs T pad Cf cf (A+4) (by linarith) H m₁ m L a'' hL ha''
  obtain ⟨L',hL',N₃,hcap⟩ := pair_cap_proof P hP Bs T pad Cf cf A hA m₁
  obtain ⟨N₄,hcanon⟩ := canon_shift_proof P hP Bs T pad Cf cf A hA m₁
  obtain ⟨N₅,hoff⟩ := offsets_to_product_proof P hP Bs T pad Cf cf
  obtain ⟨_,_,N₆,hden⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨N₇,hpadN⟩ := cap_small_power (100194*eta) (pad/2) (by norm_num [eta]) (half_pos hpad)
  obtain ⟨N₈,hsmall₁⟩ := initial_small_budget (K*a'') (by positivity) 0
  obtain ⟨N₉,hsmall₂⟩ := initial_small_budget (2*C*L) (by positivity) (m+2)
  obtain ⟨N₁₀,hsmall₃⟩ := initial_small_budget (L'*L) (by positivity) m
  obtain ⟨c',hc',N₁₁,hsave⟩ := initial_final_savings c d hc (by positivity)
  let N₀ := max 2 (max (max (max N₁ N₂) (max N₃ N₄)) (max (max (max N₅ N₆) (max N₇ N₈)) (max (max N₉ N₁₀) N₁₁)))
  refine ⟨c',hc',N₀,?_⟩
  intro F N s hN h t₁ t₂ ht₁ ht₁₂ ht₂
  dsimp [N₀] at hN
  have hN1 : 1 ≤ N := by omega
  have hprof : F.P.Ok := h.prof ▸ hP
  have hpadN' : scTau N ≤ pad/2 := by
    have hh := hpadN N (by omega)
    unfold scTau powScale
    convert hh using 1; congr 1; push_cast; ring
  have hβ := h.env.beta
  have hsmall₁' : K*sStar2 F.E N*(a''*likelihoodScale N) ≤ (N:ℝ)^(-0.1:ℝ) := by
    have hh := (hsmall₁ N (by omega) F.E.β hβ).2
    simp only [pow_zero,mul_one] at hh
    unfold sStar2
    rw [show F.E.ε N=coreRadius F.E.β N from rfl]
    calc
      _ = K*a''*(likelihoodScale N*(charge N/coreRadius F.E.β N)) := by ring
      _ ≤ _ := hh
  have hsmall₂' : 2*C*logScale N^2*(L*logScale N^m*initialBadBudget N) ≤ (N:ℝ)^(-0.1:ℝ) := by
    have hh := (hsmall₂ N (by omega) F.E.β hβ).1
    rw [pow_add] at hh
    calc
      _ = 2*C*L*(logScale N^m*logScale N^2)*initialBadBudget N := by ring
      _ ≤ _ := hh
  obtain ⟨Gh,hGh,hG⟩ := hct F N s (by omega) h (F.hatLaw N s) (Or.inl rfl)
  obtain ⟨_,hprob,hunit,_⟩ := hden F N s (by omega) h
  let Q := fun Z : Config N => |F.Pi s Z (fun _ => 0) (Icc t₁ t₂) (F.canon s Z A m₁)| ≤ (N:ℝ)^(-c')*(likelihoodScale N*scTau N)
  have hQ : MeasurableSet {Z | Q Z} := measurableSet_le (initial_Pi_meas s A P Bs T pad Cf cf h hprof hpadN' m₁ t₁ t₂ ht₁ ht₂).abs measurable_const
  let G : Set (Config N × (Fin N → Pos)) := {x | Q (shift x.1 x.2)}
  have hshift : Measurable (fun x : Config N × (Fin N → Pos) => shift x.1 x.2) := by
    apply Measurable.of_eval
    intro l
    have h1 := (measurable_pi_apply l).comp (measurable_fst : Measurable (Prod.fst : Config N × (Fin N → Pos) → Config N))
    have h2 := (measurable_pi_apply l).comp (measurable_snd : Measurable (Prod.snd : Config N × (Fin N → Pos) → Fin N → Pos))
    exact ((measurable_fst.comp h1).sub ((measurable_const (a := scRf N)).smul h2)).prodMk (measurable_snd.comp h1)
  have hGm : MeasurableSet G := hshift hQ
  have hOff : F.OffGood N s a' (fun Zh ξ => Q (shift Zh ξ)) := by
    refine ⟨G,hGm,fun _ hx => hx,Gh,hGh.1,?_,?_⟩
    · simpa only [one_mul] using hGh.2
    · intro Zh hZh
      obtain ⟨_,S,hS,hCoarse⟩ := hG Zh hZh
      let μ := Measure.pi (fun l : Fin N => F.offLaw N s (Zh l))
      let D : Set (Fin N → Pos) := {ξ | ¬∀ l, ‖ξ l‖ ≤ 1}
      letI (l : Fin N) : IsProbabilityMeasure (F.offLaw N s (Zh l)) := hprob _
      have hD : μ D = 0 := by
        apply ae_iff.mp
        rw [ae_all_iff]
        intro l
        have hmap := measurePreserving_eval (fun l : Fin N => F.offLaw N s (Zh l)) l
        rw [←ae_map_iff hmap.measurable.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const),hmap.map_eq,ae_iff]
        simpa only [not_le] using hunit (Zh l)
      let B : Set (Fin N → Pos) := {ξ | (d:ℝ)*((N:ℝ)^(-c)*(likelihoodScale N*scTau N)+
        K*sStar2 F.E N*(a''*likelihoodScale N)+2*C*logScale N^2*(L*logScale N^m*initialBadBudget N)) <
        |F.Pi s (shift Zh ξ) (fun _ => 0) (Icc t₁ t₂) S|}
      have hB : μ B ≤ (2*d:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-a''*likelihoodScale N)) :=
        by simpa only [μ,B,d,Nat.cast_pow] using hctail F N s (by omega) h Zh S hS hCoarse t₁ t₂ ht₁ ht₁₂ ht₂
      have hsub : {ξ | (Zh,ξ) ∉ G} ⊆ D ∪ B := by
        intro ξ hξ
        by_contra! hh
        have hξunit : ∀ l, ‖ξ l‖ ≤ 1 := not_not.mp (fun hd => hh (mem_union_left _ hd))
        have hξB : ξ ∉ B := fun hb => hh (mem_union_right _ hb)
        let Z := shift Zh ξ
        let S' := F.canon s Z A m₁
        have hSS' : S ⊆ S' := hS.trans (hcanon F N s (by omega) h Zh ξ hξunit).2.1
        have hdel : S'\Sᶜ = S := by
          ext l
          simp only [Finset.mem_sdiff,Finset.mem_compl,not_not]
          exact ⟨fun hx => hx.2,fun hx => ⟨hSS' hx,hx⟩⟩
        have hpair := (hcap F N s (by omega) h Z (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩) t₁ t₂ ht₁ ht₁₂ ht₂ Sᶜ).2
        change |F.Pi s Z (fun _ => 0) (Icc t₁ t₂) S' - F.Pi s Z (fun _ => 0) (Icc t₁ t₂) (S'\Sᶜ)| ≤ _ at hpair
        rw [hdel] at hpair
        have hx : 0 ≤ sStar2 F.E N := by unfold sStar2 charge Env.ε coreRadius; positivity
        have hpair' : |F.Pi s Z (fun _ => 0) (Icc t₁ t₂) S' - F.Pi s Z (fun _ => 0) (Icc t₁ t₂) S| ≤ (N:ℝ)^(-0.1:ℝ) := by
          refine hpair.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoarse.missing hL'.le) hx).trans ?_)
          have hs := (hsmall₃ N (by omega) F.E.β hβ).2
          unfold sStar2
          rw [show F.E.ε N=coreRadius F.E.β N from rfl]
          calc
            _ = L'*L*logScale N^m*(likelihoodScale N*(charge N/coreRadius F.E.β N)) := by ring
            _ ≤ _ := hs
        have hB' : |F.Pi s Z (fun _ => 0) (Icc t₁ t₂) S| ≤
          (d:ℝ)*((N:ℝ)^(-c)*(likelihoodScale N*scTau N)+(N:ℝ)^(-0.1:ℝ)+(N:ℝ)^(-0.1:ℝ)) :=
          (le_of_not_gt hξB).trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hsmall₁') hsmall₂') (by positivity))
        have ht := (abs_sub_abs_le_abs_sub (F.Pi s Z (fun _ => 0) (Icc t₁ t₂) S') (F.Pi s Z (fun _ => 0) (Icc t₁ t₂) S)).trans hpair'
        have hfin := hsave N (by omega)
        apply hξ
        change Q Z
        unfold Q
        change |F.Pi s Z (fun _ => 0) (Icc t₁ t₂) S'| ≤ _
        linarith [hB',ht,hfin]
      calc
        _ ≤ μ (D∪B) := measure_mono hsub
        _ ≤ μ D + μ B := measure_union_le _ _
        _ ≤ _ := by
          rw [hD,zero_add]
          refine hB.trans ?_
          have habsorb := initial_confidence_absorb N hN1 a' (2*(d:ℝ)) (by positivity)
          simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast,a''] using habsorb
  have hfinal := hoff F N s (by omega) h a' (fun Zh ξ => Q (shift Zh ξ)) hOff Q (fun _ _ _ hx => hx) hQ
  refine ⟨hfinal.1,hfinal.2.trans ?_⟩
  have habsorb := initial_confidence_absorb N hN1 a 2 (by norm_num)
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,a',one_mul] using habsorb
end ChaosF.Proofs
