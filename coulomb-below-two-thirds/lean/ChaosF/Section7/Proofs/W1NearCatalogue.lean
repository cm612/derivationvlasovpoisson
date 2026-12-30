module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.W1NearPastTail
public import ChaosF.Section7.Proofs.W1NearOrdinary
public import ChaosF.Section7.Proofs.ArrTubeCatalogue
public import ChaosF.Section7.Proofs.ArrGridCombine
public import ChaosF.Section6.Proofs.CurrentProbabilityCore

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical
open scoped ENNReal

/-- One catalogue class, both ordinary and past-participant counts.
The near edge is observed during its actual past window, independent
of the arbitrary test path used by the derivative guard. -/
theorem w1_near_catalogue_one (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (s t₁ t₂ y u v w : ℝ),N₀≤N→
      F.Setup s P Bs T pad Cf cf N→scRf N≤y→y≤N→y/scTau N≤u→
      F.α≤t₁→t₁≤t₂→t₂≤F.α+scTau N→0<v→0<w→v≤(t₂-t₁)*w→
      ∃ G : Set (Config N),SampleGood a 1 (productLaw F.E.f s N) G ∧
        ∀ Z∈G,∃ D : Finset (Fin N),(D.card:ℝ)≤C*logScale N^3*likelihoodScale N ∧
          ∀ W : arr_Window,W.Valid F N→
          (((Finset.univ\D).filter fun i=>arr_Window.Bounded N (Z i) ∧ W.Hit F.E s y u (Z i)).card:ℝ)≤
            C*logScale N^3*(1+N*arr_tube_vol N y u) ∧
          ∀ k : ℕ,∀ M : Fin k→Fin 2→Fin N,Function.Injective (Function.uncurry M)→
            (∀ e,arr_Window.Bounded N (Z (M e 0)) ∧ W.Hit F.E s y u (Z (M e 0)) ∧
              w1NearPast F s t₁ t₂ v w (Z (M e 0)) (Z (M e 1)) ∧ ∀ i,M e i∉D)→
            (k:ℝ)≤C*logScale N^3*(1+(N:ℝ)^2*arr_tube_vol N y u*(t₂-t₁)*v^2*(w*min 1 (w^3))) := by
  obtain ⟨A,hA,Na,hcat⟩ := arr_tube_catalogue P Bs T pad Cf cf
  obtain ⟨B,hB,Nb,hOrd⟩ := w1_near_ordinary_batch (a+1) (by positivity) 198
  obtain ⟨C,hC,Nc,hPast⟩ := w1_near_past_batch P hP Bs T pad Cf cf (a+1) (by positivity) 198
  let D₀ := (B+C)*(1+A)
  have hD₀ : 0<D₀ := by unfold D₀; positivity
  refine ⟨D₀,hD₀,Na+Nb+Nc,?_⟩
  intro F N s t₁ t₂ y u v w hN hF hy hyN hu ht₁ ht₂ htτ hv hw hvw
  obtain ⟨R,hR,hRm,hcover⟩ := hcat F N s (by omega) hF y u hy hyN hu
  let μ := RepulsiveChaos.markLaw F.E.f s
  have hs : s∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.env.data.pad_pos,hF.ok.start,hF.mem.1],by linarith [hF.env.data.pad_pos,hF.ok.stop,hF.mem.2]⟩
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hF.env.data.toDensData s hs).1
  let V := arr_tube_vol N y u
  let M := A*logScale N^2*V
  have hV : 0≤V := arr_tube_vol_nonneg ((Real.rpow_nonneg (Nat.cast_nonneg _) _ : 0≤scRf N).trans hy) u
  have hM : 0≤M := by unfold M; positivity
  obtain ⟨Go,hGo,hgo⟩ := hOrd N (by omega) hF.two μ R M hR hM hRm
  obtain ⟨Gp,hGp,hgp⟩ := hPast F N s t₁ t₂ v w (by omega) hF ht₁ ht₂ htτ hv hw hvw R M hR hM hRm
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by have := hF.two; omega)) (by norm_num [eta])
  have hLog := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  change 1≤logScale N at hLog
  have hLog₀ : 0≤logScale N := zero_le_one.trans hLog
  refine ⟨Go∩Gp,current_sample_inter a hp hGo hGp,?_⟩
  intro Z hZ
  obtain ⟨Do,hDo,hdo⟩ := hgo Z hZ.1
  obtain ⟨Dp,hDp,hdp⟩ := hgp Z hZ.2
  let D := Do∪Dp
  have hcard : (D.card:ℝ)≤D₀*logScale N^3*likelihoodScale N := by
    have h := (show (D.card:ℝ)≤(Do.card:ℝ)+Dp.card by exact_mod_cast Finset.card_union_le Do Dp).trans (add_le_add hDo hDp)
    have h' : B*logScale N+C*logScale N≤D₀*logScale N^3 := by
      have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLog (show 1≤(3:ℕ) by norm_num)) (show 0≤B+C by positivity)
      have h₂ : B+C≤D₀ := by unfold D₀; nlinarith only [mul_nonneg (show 0≤B+C by positivity) hA.le]
      exact (show B*logScale N+C*logScale N=(B+C)*logScale N^1 by ring).le.trans
        (h₁.trans (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hLog₀ _)))
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right h' (zero_le_one.trans hp)])
  refine ⟨D,hcard,?_⟩
  intro W hW
  obtain ⟨U,hU,hinc⟩ := hcover W hW
  constructor
  · let S := (Finset.univ\D).filter fun i=>arr_Window.Bounded N (Z i) ∧ W.Hit F.E s y u (Z i)
    have hs' : S⊆(Finset.univ\Do).filter fun i=>Z i∈U := by
      intro i hi
      obtain ⟨hi,hb,hh⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hi'=> (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ hi')⟩,
        hinc (Z i) hb u (Or.inl le_rfl) hh⟩
    have H := (show (S.card:ℝ)≤_ by exact_mod_cast Finset.card_le_card hs').trans (hdo U hU)
    have hNv : 0≤(N:ℝ)*V := by positivity
    refine H.trans ?_
    unfold M D₀
    have hL₂ := one_le_pow₀ (n:=2) hLog
    have hL₃ : logScale N≤logScale N^3 := by simpa only [pow_one] using pow_le_pow_right₀ hLog (show 1≤(3:ℕ) by norm_num)
    have hB₁ : B≤B+C := by linarith
    have hBA : B*A≤(B+C)*(1+A) := by nlinarith only [hB.le,hC.le,mul_nonneg hC.le hA.le]
    have hBC : B≤(B+C)*(1+A) := by nlinarith only [hB.le,hC.le,mul_nonneg (show 0≤B+C by positivity) hA.le]
    have hL₀ : 0≤logScale N := hLog₀
    have H₁ := (mul_le_mul hBC hL₃ hL₀ (by positivity : 0≤(B+C)*(1+A)))
    have H₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBA (pow_nonneg hL₀ 3)) hNv
    nlinarith only [H₁,H₂]
  · intro k I hI h
    have H := hdp U hU k I hI (fun e=>by
      obtain ⟨hb,hh,hp',hD⟩ := h e
      exact ⟨hinc _ hb u (Or.inl le_rfl) hh,hp',fun i hi=>hD i (Finset.mem_union_right _ hi)⟩)
    let X := (N:ℝ)^2*V*(t₂-t₁)*v^2*(w*min 1 (w^3))
    have hX : 0≤X := by unfold X; positivity
    have hL₃ : logScale N≤logScale N^3 := by simpa only [pow_one] using pow_le_pow_right₀ hLog (show 1≤(3:ℕ) by norm_num)
    have hCA : C*A≤D₀ := by unfold D₀; nlinarith only [hB.le,hC.le,mul_nonneg hB.le hA.le]
    have hC₀ : C≤D₀ := by unfold D₀; nlinarith only [hB.le,hC.le,mul_nonneg (show 0≤B+C by positivity) hA.le]
    change _≤D₀*logScale N^3*(1+X)
    refine H.trans ?_
    have he : C*logScale N*(1+(N:ℝ)^2*(t₂-t₁)*v^2*(w*min 1 (w^3))*M)=
        C*logScale N+(C*A)*logScale N^3*X := by unfold X M; ring
    rw [he]
    have hh₁ := mul_le_mul hC₀ hL₃ hLog₀ hD₀.le
    have hh₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA (pow_nonneg hLog₀ 3)) hX
    nlinarith only [hh₁,hh₂]

end ChaosF.Proofs
