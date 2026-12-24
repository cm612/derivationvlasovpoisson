module
public import ChaosF.Section5.Proofs.CoefEnvelopeEvent
public import ChaosF.Section5.Proofs.CoefTransfer
public import ChaosF.Section5.Proofs.CoefConstants

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- Exact frozen S5.coef_lists. The discarded labels are receiving
anchors only, so every bound still uses all original source labels. -/
theorem coef_lists_proof (T pad Cf cf a CM : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G,
        let A := coefA I E back M w
        ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
          (∀ i ∈ Dᶜ, ‖(w i).2‖ ≤ logScale N ^ 2) ∧
          (∀ i ∈ Dᶜ, ((Finset.univ.filter fun k => tStar N < ‖A i k‖ ∨ tStar N < ‖A k i‖).card : ℝ) ≤ C * logScale N ^ m) ∧
          (∀ i ∈ Dᶜ, ∀ k, ‖A i k‖ ≤ Real.sqrt (scH N / likelihoodScale N)) ∧
          (∀ i ∈ Dᶜ, ∀ k, tStar N < ‖A i k‖ → ‖(w i).1 - (w k).1‖ ≤ C * logScale N ^ m * scH N) ∧
          ∑ i ∈ Dᶜ, ∑ k ∈ (Finset.univ.erase i).filter (fun k => tStar N < ‖A i k‖), ‖A i k‖ ^ 2 ≤ C * logScale N ^ m * scH N := by
  by_cases hp : 0 < pad
  swap
  · exact ⟨1,one_pos,0,2,fun E hE=>(hp hE.data.pad_pos).elim⟩
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1,one_pos,0,2,fun E hE=>(hCf hE.data.C_pos).elim⟩
  obtain ⟨C,Cr,Cs,hC,hCr,hCs,k,N₀,hG⟩ := coef_envelope_events T pad Cf cf a CM hp hCf ha
  obtain ⟨C',hC',m,hconst⟩ := coef_constants C Cr Cs Cf a hC hCr hCs hCf ha k
  refine ⟨C',hC',m,N₀,?_⟩
  intro E hE hET N hN h2 I hI ht back M hM
  let h := scH N
  let p := likelihoodScale N
  let L := logScale N
  let U := coefEnvelope E N Cf CM I.b
  have hb : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  obtain ⟨hpad,hU,hfar,n,hn,G,hGp,hGw⟩ := hG E hE hET N hN h2 I.b hb
  obtain ⟨hh,_,_,_,hp',_,_,hh1,_,_,_,_,_⟩ := future_step_scales N h2
  obtain ⟨hts,_,_⟩ := coef_large_scales N h2
  have hL : 1 ≤ L := mid_logScale_one_le N h2
  have hL0 : 0 ≤ L := by linarith
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn0 _
  have hbp : I.b∈paddedWindow E.T pad := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have hcW : I.b-h∈paddedWindow E.T pad := ⟨by linarith [hb.1],by linarith [hb.2,hh]⟩
  have htE : I.InTime E.T := hET ▸ ht
  refine ⟨G,hGp,?_⟩
  intro w hw A
  obtain ⟨D₀,hD₀,hrow,hB,hV,hF⟩ := hGw w hw
  let B := univ.filter (fun i=>L^2 < ‖(w i).2‖)
  obtain ⟨D,hsub,hDc,hno,hdeg,hcap,hsum⟩ := coef_select U w (fun x y=>(hU x y).1) (fun x y=>(hU x y).2)
    (tStar N) (h/p) (Cr*L^k) (C*L^3*h) (C*L^3*p) hts (div_nonneg hh.le hp'.le)
    (coef_tStar_cap N h2) (by positivity) D₀ B hrow n hV hF
  obtain ⟨hDc',hdeg',hloc',hsum'⟩ := hconst L p h n D₀.card B.card hL hp' hh (Nat.cast_nonneg _) hn
    (Nat.cast_nonneg _) hD₀ (Nat.cast_nonneg _) hB
  have hdiag (i : Fin N) : A i i=0 := by unfold A coefA; simp
  have hnorm (i j : Fin N) (hij : i≠j) : ‖A i j‖ ≤ U (w i) (w j) := by
    unfold A coefA
    rw [if_neg hij.symm]
    have hdom := coef_abs_dominates hE h2 I htE (hI.1.symm ▸ hh) hε (hI.1.symm ▸ hpad) back (w i) (w j)
    rw [hI.1] at hdom
    refine (hM.bound _ _).trans ?_
    calc
      _ ≤ max 1 CM*‖endImp I E back (w i) (w j)‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ ≤ U (w i) (w j) := mul_le_mul_of_nonneg_left hdom (zero_le_one.trans (le_max_left _ _))
  obtain ⟨hdegA,hcapA,hsumA⟩ := coef_transfer U w (fun x y=>(hU x y).1) (fun x y=>(hU x y).2)
    A hdiag hnorm D (tStar N) (h/p) (Cr*L^k) (2*Real.exp 1*(C*L^3*h)+2*(n:ℝ)*2*(2*(Cr*L^k)*(h/p)))
    hts (div_nonneg hh.le hp'.le) hdeg hcap hsum
  have hspeed (i : Fin N) (hi : i∉B) : ‖(w i).2‖ ≤ L^2 := by
    by_contra! h
    exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨D,hDc.trans hDc',?_,fun i hi=>(hdegA i hi).trans hdeg',hcapA,?_,hsumA.trans hsum'⟩
  · intro i hi
    exact hspeed i (fun he=>(mem_compl.mp hi) (hsub (Finset.mem_union_right _ he)))
  · intro i hi j hij
    have he : i≠j := by
      intro hh; subst j; rw [hdiag,norm_zero] at hij; exact (not_lt_of_ge hts.le) hij
    have hUbig := hij.trans_le (hnorm i j he)
    have hiB : i∉B := fun he=>(mem_compl.mp hi) (hsub (Finset.mem_union_right _ he))
    have hjB : j∉B := fun hmem=>hno i (mem_compl.mp hi) j he hUbig (Finset.mem_union_right _ hmem)
    have hdist : ‖(w i).1-(w j).1‖ ≤ 4*(1+Cf)*L^2*h := by
      by_contra! hd
      have hF := coef_abs_far hE h2 hε hh hh1 hbp hcW (w i) (w j) (hspeed i hiB) (hspeed j hjB) hd
      have hbound : U (w i) (w j) ≤ tStar N := by
        refine (mul_le_mul_of_nonneg_left hF (zero_le_one.trans (le_max_left _ _))).trans ?_
        exact (show max 1 CM*((1+2*Cf)*charge N/h)=max 1 CM*(1+2*Cf)*(charge N/h) by ring) ▸ hfar
      exact not_lt_of_ge hbound hUbig
    exact hdist.trans (mul_le_mul_of_nonneg_right hloc' hh.le)

end ChaosF.Proofs
