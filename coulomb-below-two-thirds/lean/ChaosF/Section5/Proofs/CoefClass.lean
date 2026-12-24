module
public import ChaosF.Section5.Proofs.CoefClassExteriorRows
public import ChaosF.Section5.Proofs.CoefNearEvent
public import ChaosF.Section5.Proofs.CoefClassAssembly
public import ChaosF.Section5.Proofs.CoefEnvelopeList

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory Classical ChaosF.S5
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- Exact frozen S5.coef_class. The event and deletion list are
chosen before either the clipping level or map is specified. -/
theorem coef_class_proof (T pad Cf cf a CM : ℝ) (ha : 0 < a) (Bs : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∀ J : Finset (Fin N), ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G,
        ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
          ∀ ell ∈ Ioc (0 : ℝ) 1, ∀ g : Phase → Phase × ℝ, IsClip ell (tStar N) g → let ci := fun i => ∑ k ∈ J.erase i, g (coefA I E back M w i k)
            (∀ i ∈ Dᶜ, ‖ci i‖ ≤ C * logScale N ^ m * min (ell + tStar N + eStar N) (Real.sqrt (scH N / likelihoodScale N) + tStar N + eStar N)) ∧
            ∑ i ∈ Dᶜ, ‖ci i‖ ^ 2 ≤ C * logScale N ^ m * scH N := by
  by_cases hp : 0 < pad
  swap
  · exact ⟨1,one_pos,0,2,fun E hE=>(hp hE.data.pad_pos).elim⟩
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1,one_pos,0,2,fun E hE=>(hCf hE.data.C_pos).elim⟩
  obtain ⟨χ,hχ⟩ := RepulsiveChaos.radialCutoff_exists
  obtain ⟨Cl,hCl,kl,Nl,hList⟩ := coef_envelope_list T pad Cf cf (a+2) CM hp hCf (by linarith)
  obtain ⟨Cn,hCn,kn,Nn,hNear⟩ := coef_near_event χ hχ T pad Cf cf (a+2) CM hp hCf (by linarith)
  obtain ⟨Ce,hCe,ke,Ne,hExt⟩ := coef_class_exterior_event χ hχ T pad Cf cf (a+2) (by linarith)
  let c := max 1 CM
  let R := c*(16+2*Cf)
  let K := 1+Cl+Cn+Ce+2*c*Ce+(2*c)^2*Ce
  let k := max kl (max kn ke)
  let C := (24+2*R)*K^2
  have hc : 1 ≤ c := le_max_left _ _
  have hc0 : 0 ≤ c := by linarith
  have hR : 0 ≤ R := by unfold R; positivity
  have hK : 1 ≤ K := by unfold K; linarith [show 0 ≤ 2*c*Ce by positivity,show 0 ≤ (2*c)^2*Ce by positivity]
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,2*k,max Nl (max Nn Ne),?_⟩
  intro E hE hET N hN h2 I hI ht back M hM J
  let h := scH N
  let p := likelihoodScale N
  let L := logScale N
  let Λ := K*L^k
  let b := coefExteriorCap Cf CM N
  let z := Real.sqrt (h/p)
  let e := eStar N
  have hb : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  obtain ⟨hpad,hU,Gl,hGl,hGl'⟩ := hList E hE hET N (by omega) h2 I.b hb
  obtain ⟨Gn,hGn,hGn'⟩ := hNear E hE hET N (by omega) h2 I.b hb
  obtain ⟨Ge,hGe,hGe'⟩ := hExt E hE hET N (by omega) h2 I hI ht J
  have hp' : 1 ≤ p := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hGln := future_good_inter h2 hGl hGn
  have hGe1 : SampleGood (a+1) 1 (productLaw E.f I.b N) Ge := by
    refine ⟨hGe.1,hGe.2.trans ?_⟩
    simp only [one_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have hGood : SampleGood a 1 (productLaw E.f I.b N) ((Gl∩Gn)∩Ge) := by
    refine ⟨hGln.1.inter hGe1.1,?_⟩
    rw [Set.compl_inter,one_mul]
    have he := add_le_add hGln.2 hGe1.2
    simp only [one_mul] at he
    exact (measure_union_le _ _).trans (he.trans (confidence_two le_rfl hp'))
  obtain ⟨hh,_,hd,hq,_,_,_,_,_,_,_,_,_⟩ := future_step_scales N h2
  obtain ⟨hts,_,_⟩ := coef_large_scales N h2
  have hL : 1 ≤ L := mid_logScale_one_le N h2
  have hLk : 1 ≤ L^k := one_le_pow₀ hL
  have hΛ : 1 ≤ Λ := by unfold Λ; exact one_le_mul_of_one_le_of_one_le hK hLk
  have hkl : L^kl ≤ L^k := pow_le_pow_right₀ hL (by unfold k; omega)
  have hkn : L^kn ≤ L^k := pow_le_pow_right₀ hL (by unfold k; omega)
  have hke : L^ke ≤ L^k := pow_le_pow_right₀ hL (by unfold k; omega)
  have hΛl : Cl*L^kl ≤ Λ := mul_le_mul (by unfold K; linarith [show 0 ≤ 2*c*Ce by positivity,show 0 ≤ (2*c)^2*Ce by positivity]) hkl (by positivity) (by linarith)
  have hΛn : Cn*L^kn ≤ Λ := mul_le_mul (by unfold K; linarith [show 0 ≤ 2*c*Ce by positivity,show 0 ≤ (2*c)^2*Ce by positivity]) hkn (by positivity) (by linarith)
  have hΛe : Ce*L^ke ≤ Λ := mul_le_mul (by unfold K; linarith [show 0 ≤ 2*c*Ce by positivity,show 0 ≤ (2*c)^2*Ce by positivity]) hke (by positivity) (by linarith)
  have hΛe1 : 2*c*(Ce*L^ke) ≤ Λ := by
    have he := mul_le_mul (show 2*c*Ce ≤ K by unfold K; linarith [show 0 ≤ (2*c)^2*Ce by positivity]) hke (by positivity) (by linarith)
    nlinarith only [he]
  have hΛe2 : (2*c)^2*(Ce*L^ke) ≤ Λ := by
    have he := mul_le_mul (show (2*c)^2*Ce ≤ K by unfold K; linarith [show 0 ≤ 2*c*Ce by positivity]) hke (by positivity) (by linarith)
    nlinarith only [he]
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have htE : I.InTime E.T := hET ▸ ht
  have hb0 : 0 ≤ b := by unfold b coefExteriorCap; positivity
  have he0 : 0 ≤ e := by unfold e eStar a0 scD; positivity
  have hbR : b ≤ R*e := mul_le_mul_of_nonneg_left (coef_class_scales N h2).2.2.2 hR
  refine ⟨_,hGood,?_⟩
  intro w hw
  obtain ⟨Dl,hDl,hdegree,hcap,hbig⟩ := hGl' w hw.1.1
  obtain ⟨Dn,hDn,hnrow,hnsq⟩ := hGn' w hw.1.2
  obtain ⟨De,hDe,herow,hesq⟩ := coef_class_ext_rows hχ hE I hI htE (hI.1.symm ▸ hh) hε (hI.1.symm ▸ hpad) back M hM J w (Ce*L^ke) (hGe' w hw.2)
  let D := Dl∪Dn∪De
  have hsl : Dl⊆D := subset_union_left.trans subset_union_left
  have hsn : Dn⊆D := subset_union_right.trans subset_union_left
  have hse : De⊆D := subset_union_right
  have hDc : (D.card:ℝ) ≤ 3*Λ*p := by
    have h1 := (show (D.card:ℝ) ≤ ((Dl∪Dn).card:ℝ)+De.card by exact_mod_cast card_union_le (Dl∪Dn) De)
    have h2 := (show ((Dl∪Dn).card:ℝ) ≤ (Dl.card:ℝ)+Dn.card by exact_mod_cast card_union_le Dl Dn)
    linarith only [h1,h2,hDl,hDn,hDe,mul_le_mul_of_nonneg_right hΛl (by linarith : 0 ≤ p),mul_le_mul_of_nonneg_right hΛn (by linarith : 0 ≤ p),mul_le_mul_of_nonneg_right hΛe (by linarith : 0 ≤ p)]
  let A := coefA I E back M w
  let B := fun i j=>M (w i) (coefExterior χ I E back (w i) (w j))
  let U := fun i j=>coefEnvelope E N Cf CM I.b (w i) (w j)
  let W := fun i j=>coefNearKernel χ E N Cf CM I.b (w i) (w j)
  have hPair (i j : Fin N) (hij : j≠i) :
      ‖A i j‖ ≤ U i j ∧ ‖B i j‖ ≤ U i j ∧ ‖B i j‖ ≤ b ∧
      ‖A i j-B i j‖ ≤ c*coefNearAbs χ E N h (scd N) I.b (w i) (w j) := by
    have he := coef_class_pair hχ hE h2 I hI htE (hI.1.symm ▸ hh) (hI.2.symm ▸ hd) hε (hI.1.symm ▸ hpad) back M hM (w i) (w j)
    simpa only [A,coefA,if_neg hij,hI.1,hI.2,B,U,b,c,h] using he
  have hW0 (i j : Fin N) : 0 ≤ W i j := le_min (add_nonneg hts.le hb0)
    (mul_nonneg hc0 (coef_near_abs_le hχ hE hε hh hd
      (show I.b∈paddedWindow E.T pad from ⟨by linarith [hb.1],by linarith [hb.2]⟩)
      (show I.b-h∈paddedWindow E.T pad from ⟨by linarith [hb.1],by linarith [hb.2,hh]⟩) (w i) (w j)).1)
  have hsmall (i : Fin N) (_hi : i∉D) (j : Fin N) (hij : j≠i) (hu : U i j ≤ tStar N) : ‖A i j-B i j‖ ≤ W i j := by
    have hp := hPair i j hij
    exact le_min ((norm_sub_le _ _).trans (add_le_add (hp.1.trans hu) hp.2.2.1)) hp.2.2.2
  have hdeg (i : Fin N) (hi : i∉D) :
      (((J.erase i).filter (fun j=>tStar N < U i j)).card:ℝ) ≤ Λ := by
    have hs : (J.erase i).filter (fun j=>tStar N < U i j)⊆univ.filter (fun j=>i≠j ∧ tStar N < U i j) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,(mem_erase.mp (mem_filter.mp hj).1).1.symm,(mem_filter.mp hj).2⟩
    exact (show (((J.erase i).filter (fun j=>tStar N < U i j)).card:ℝ) ≤ (univ.filter (fun j=>i≠j ∧ tStar N < U i j)).card by exact_mod_cast Finset.card_le_card hs).trans
      ((hdegree i (fun h=>hi (hsl h))).trans hΛl)
  have hbig' : ∑ i∈Dᶜ,∑ j∈(J.erase i).filter (fun j=>tStar N < U i j),U i j^2 ≤ Λ*h := by
    refine (sum_le_sum (fun i _=>sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset_erase i (subset_univ J))) (fun _ _ _=>sq_nonneg _))).trans ?_
    exact (sum_le_sum_of_subset_of_nonneg (compl_subset_compl.mpr hsl) (fun i _ _=>sum_nonneg fun _ _=>sq_nonneg _)).trans
      (hbig.trans (mul_le_mul_of_nonneg_right hΛl hh.le))
  have hout (i : Fin N) (hi : i∉D) : ‖∑ j∈J.erase i,B i j‖ ≤ Λ*e :=
    (herow i (fun h=>hi (hse h))).trans (mul_le_mul_of_nonneg_right hΛe1 he0)
  have houtSq : ∑ i∈Dᶜ,‖∑ j∈J.erase i,B i j‖^2 ≤ Λ*h :=
    (sum_le_sum_of_subset_of_nonneg (compl_subset_compl.mpr hse) (fun i _ _=>sq_nonneg _)).trans
      (hesq.trans (mul_le_mul_of_nonneg_right hΛe2 hh.le))
  have hnear (i : Fin N) (hi : i∉D) : ∑ j∈J.erase i,W i j ≤ Λ*(tStar N+b) :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (subset_univ J)) (fun j _ _=>hW0 i j)).trans
      ((hnrow i (fun h=>hi (hsn h))).trans (mul_le_mul_of_nonneg_right hΛn (add_nonneg hts.le hb0)))
  have hnearSq : ∑ i∈Dᶜ,(∑ j∈J.erase i,W i j)^2 ≤ Λ*h := by
    refine (sum_le_sum (fun i _=>pow_le_pow_left₀ (sum_nonneg fun j _=>hW0 i j)
      (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (subset_univ J)) (fun j _ _=>hW0 i j)) 2)).trans ?_
    exact (sum_le_sum_of_subset_of_nonneg (compl_subset_compl.mpr hsn) (fun i _ _=>sq_nonneg _)).trans (hnsq.trans (mul_le_mul_of_nonneg_right hΛn hh.le))
  have hA := coef_class_assemble J D A B U W (tStar N) b e z h Λ R hts.le hb0 he0 (Real.sqrt_nonneg _) hh.le hΛ hR hbR
    (fun i _ j _=>hU _ _) (fun i _ j _=>hW0 i j)
    (fun i _ j hj=>(hPair i j hj).1) (fun i _ j hj=>⟨(hPair i j hj).2.1,(hPair i j hj).2.2.1⟩)
    (fun i hi j hj=>hcap i (fun h=>hi (hsl h)) j hj) hsmall hdeg hbig' hout houtSq hnear hnearSq
  have hΛC : 3*Λ ≤ C*L^(2*k) := by
    unfold C Λ
    rw [show 2*k=k*2 by omega,pow_mul]
    have he : 1 ≤ K*L^k := hΛ
    nlinarith only [mul_nonneg (show 0 ≤ R by exact hR) (sq_nonneg (K*L^k)),mul_nonneg (show 0 ≤ K*L^k by positivity) (sub_nonneg.mpr he)]
  have hΛC1 : (3+2*R)*Λ ≤ C*L^(2*k) := by
    unfold C Λ
    rw [show 2*k=k*2 by omega,pow_mul]
    nlinarith only [mul_nonneg (show 0 ≤ K*L^k by positivity) (sub_nonneg.mpr hΛ),
      mul_nonneg (show 0 ≤ 2*R*(K*L^k) by positivity) (sub_nonneg.mpr hΛ)]
  have hΛC2 : 18*Λ^2 ≤ C*L^(2*k) := by
    unfold C Λ
    rw [show 2*k=k*2 by omega,pow_mul]
    nlinarith only [mul_nonneg hR (sq_nonneg (K*L^k)),sq_nonneg (K*L^k)]
  refine ⟨D,hDc.trans (mul_le_mul_of_nonneg_right hΛC (by linarith : 0 ≤ p)),?_⟩
  intro ell hell g hg ci
  obtain ⟨hr,hs⟩ := hA ell hell.1.le g hg
  refine ⟨fun i hi=>(hr i hi).trans (mul_le_mul_of_nonneg_right hΛC1 (le_min (by positivity [hell.1.le]) (by positivity))),hs.trans (mul_le_mul_of_nonneg_right hΛC2 hh.le)⟩

end ChaosF.Proofs
