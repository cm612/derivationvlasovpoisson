module

public import ChaosF.Section7.Proofs.OutInnerPoint
public import ChaosF.Section7.Proofs.OutInnerScale
public import ChaosF.Section7.Proofs.OutInnerTrim
public import ChaosF.Section7.Proofs.OutInnerTests

/-! # Passing from the original inner lists to the restart list -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S7 Classical

theorem out_inner_det (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ)
    (m₁ : ℕ) (B B' : ℝ) (hB : 0 < B) (hB' : 0 < B') (m m' : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ M N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T →
        ∀ Z : ℝ → Config N, E.Solution Z → likelihoodScale N ≤ I.P →
          ∀ S S₂, S4.InnerLists I E χ Z (B * logScale N ^ m) m₁ S S₂ →
            (∀ u ∈ Icc I.a I.b, ∑ i ∈ Finset.univ.filter (fun i => logScale N ^ 2 / 2 ≤ ‖(Z u i).2‖),
                (1 + ‖(Z u i).2‖) ≤ B' * logScale N ^ m' * likelihoodScale N) →
            (∀ back, InlData I E χ back (Z (I.from' back)) B' m' B' m' B' m' B' m') →
            ∃ S', StepList I E χ Z eta (C * logScale N ^ M) m₁ S' := by
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1,one_pos,0,0,fun E hE => (hCf hE.data.C_pos).elim⟩
  obtain ⟨n₁, hsmall⟩ := out_inner_small B hB m
  obtain ⟨A, hA, l, n₂, hmiss⟩ := miss_sum_proof χ hχ T pad Cf cf B m m₁
  let D := 3*(2*(B+(m₁:ℝ)*(4*B'+2*A))+B')+B+B'
  let k := m+m'+l+2
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨A', hA', l', n₃, hmiss'⟩ := miss_sum_proof χ hχ T pad Cf cf D k m₁
  obtain ⟨K, hK, n₄, hpoint⟩ := out_inner_point χ hχ pad Cf cf hCf
  let C := D+A'+K*(1+B+D)
  let M := k+l'
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, M, max n₁ (max n₂ (max n₃ n₄)), ?_⟩
  intro E hE hET N hN hN2 I hI ht Z hZ hp S S₂ hS hFast hData
  have htE : I.InTime E.T := hET.symm ▸ ht
  obtain ⟨hh, _, hd, _, _⟩ := miss_step_scales I hN2 (Or.inl hI)
  have hP : 0 ≤ I.P := le_trans (by unfold likelihoodScale; positivity) hp
  have hq : 0 ≤ charge N := by unfold charge; positivity
  set L := logScale N
  have hL : 1 ≤ L := by
    unfold L logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have : (2:ℝ) ≤ N := by exact_mod_cast hN2
    linarith [Real.exp_one_lt_d9]
  have hL0 := zero_le_one.trans hL
  let δ := Step.regErr (B*L^m) N
  have hδ0 : 0 ≤ δ := by unfold δ Step.regErr scH scds powScale; positivity
  obtain ⟨he, herr, hrel⟩ := hsmall N (by omega) hN2
  have hδ : δ ≤ (N:ℝ)^(-eta)*I.d := by rw [hI.2]; exact herr
  have hδd : δ ≤ I.d/8 :=
    hδ.trans ((mul_le_mul_of_nonneg_right he hd.le).trans_eq (by ring))
  obtain ⟨U, hU, htest⟩ := out_inner_tests I E χ Z htE hh hd hp B' m' hB'.le hL hData
  have hm := hmiss E hE hET N (by omega) hN2 I (Or.inl hI) ht Z hZ δ S hδd hS.source
  obtain ⟨S', hsub, hdis, hraw, hrow⟩ := out_inner_trim hN2 I E χ hχ hE htE (Or.inl hI) Z hZ S
    δ (B*L^m) (B'*L^m') (A*L^l) m₁ hS.source hp (by positivity) (by positivity) (by positivity)
    hFast hm U hU
  specialize htest S' (fun i hi => mem_compl.mpr (Finset.disjoint_left.mp hdis hi))
  obtain ⟨hBD, hB'D, hrawD⟩ := out_inner_budget L B B' A hL hB hB' hA m m' l m₁
  have enlarge {a b : ℝ} (hab : a ≤ b) (hs : I.IsContactList E Z δ a m₁ S') :
      I.IsContactList E Z δ b m₁ S' :=
    contact_list_restrict I E Z δ a b hab m₁ S' S' subset_rfl hs hs.list.closed
      (hs.list.missing.trans (mul_le_mul_of_nonneg_right hab hP)) hq hh.le hd
      (hs.omitted.trans (mul_le_mul_of_nonneg_right hab hP))
  have hret : I.IsContactList E Z δ (D*L^k) m₁ S' := enlarge hrawD hraw
  have mono (R : ℝ) (r : ℕ) (hR : R ≤ C) (hr : r ≤ M) : R*L^r ≤ C*L^M :=
    mul_le_mul hR (pow_le_pow_right₀ hL hr) (by positivity) hC.le
  have hK0 : 0 ≤ K*(1+B+D) := by positivity
  have hDC := mono D k (by unfold C; linarith) (by unfold M; omega)
  have hAC := mono A' l' (by unfold C; linarith) (by unfold M; omega)
  have hKC : K*(1+B*L^m+D*L^k) ≤ C*L^M := by
    refine le_trans ?_ (mono (K*(1+B+D)) M (by unfold C; linarith) le_rfl)
    rw [mul_assoc K, add_mul (1+B) D, add_mul 1 B, one_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (one_le_pow₀ hL)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by unfold M k; omega)) hB.le))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by unfold M; omega)) hD.le)) hK.le
  have hBC : B*L^m ≤ C*L^M := hBD.trans hDC
  have hfinal := enlarge hDC hret
  refine ⟨S', { hfinal with error := fun i hi u hu b => (hfinal.error i hi u hu b).trans hδ },
    fun b => contact_prices_restrict I E hE htE hN2 hh b _ _ _ hsub _ _ hBC (hS.prices b).1,
    ?_, ?_, fun b i => ((htest b).1 i).trans (hB'D.trans hDC), ?_, ?_⟩
  · intro b
    obtain ⟨s, hs, hsq⟩ := hS.square b
    refine ⟨s, fun i hi => hs i (hsub hi), ?_⟩
    rw [← hI.1] at hsq
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg (s i))).trans
      (hsq.trans (mul_le_mul_of_nonneg_right hBC hh.le))
  · intro b
    exact (hmiss' E hE hET N (by omega) hN2 I (Or.inl hI) ht Z hZ δ S' hδd hret b).trans
      (mul_le_mul_of_nonneg_right hAC (by positivity))
  · intro b i hi j hj hij u hu
    exact (hS.relative b i (hsub hi) j (hsub hj) hij u hu).trans
      (mul_le_mul_of_nonneg_right hrel ((norm_nonneg _).trans (le_max_right _ _)))
  · intro b i hi u hu
    have ha : 0 ≤ a0 I.d N := by unfold a0 scD likelihoodScale charge; positivity
    have hpr := contact_prices_restrict I E hE htE hN2 hh b _ _ _ hsub _ (D*L^k) hBD (hS.prices b).1
    refine (hpoint N (by omega) hN2 I E hE (Or.inl hI) htE Z hZ b S S' hsub
      (B*L^m) (D*L^k) δ m₁ (by positivity) (by positivity) hδ0 hδd hS.source hret hpr
      ?_ i hi (hrow b i hi) u hu ?_).trans
      (mul_le_mul_of_nonneg_right hKC (add_nonneg (by positivity)
        (sum_nonneg fun j _ => (contact_price_positive I E hE htE hN2 hh b _ _).2.2)))
    · intro i hi j hj hij v hv
      refine (hS.relative b i (hsub hi) j (hsub hj) hij v hv).trans ?_
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (hrel.trans (he.trans (by norm_num)))
        ((norm_nonneg _).trans (le_max_right _ _))
    · exact ((htest b).2 i hi u hu).trans (mul_le_mul_of_nonneg_right hB'D (by positivity))

end ChaosF.Proofs
