module
public import ChaosF.Section4.Proofs.ContactInsertion
public import ChaosF.Section4.Proofs.ContactStepArithmetic

@[expose] public section
namespace ChaosF.Proofs
open Set Classical S4
set_option backward.isDefEq.respectTransparency false

/-- For each class the insertion cost is controlled by k times the low
window count, or by the speed-tail mass divided by the class speed for
high windows. The remaining exponentially small tail costs only k. -/
theorem contact_step_insertion_budget {N n : ℕ} (hN : 2≤N) (hL : 40≤logScale N)
    (hn : (n:ℝ)≤(N:ℝ)^10) (CR Cs : ℝ) (hCR : 1≤CR) (hCs : 0≤Cs)
    (U : Finset (Fin N)) (hU : (U.card:ℝ)≤CR*likelihoodScale N)
    (γ : ℝ→Config N) (tf : ℝ) (htf : 0≤tf) (hth : tf≤scH N)
    (hFast : ∀ u∈Icc 0 tf,∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(γ u i).2‖),
      (1+‖(γ u i).2‖)≤Cs*likelihoodScale N)
    (B V₀ V₁ M : ℝ) (hM : 1≤M) (v₀ : Pos) (hclass : SpeedClass N B V₀ V₁ v₀)
    (t : Fin n→ℝ) (y : Fin n→Pos) (ht : ∀ j,t j∈Icc 0 tf)
    (hTube : ContactTubes t y (hc (scH N) N/B) (20*contactRPlus N) M V₀ V₁) :
    let a := hc (scH N) N/B
    let s := fun j=>contactWindowStart a (t j)
    let G := 21168*M*logScale N^12
    contactEndpoint U γ (contactGateFactor B V₀ V₁ (contactRPlus N) t y) s ≤
      G*(CR+2*Cs)*pPlus (scH N) N := by
  intro a s G
  have hL1 : 1≤logScale N := by linarith
  obtain ⟨hB,hup,hlo,_,_⟩ := contact_speed_parameters N hL1 B V₀ V₁ v₀ hclass
  have hB' : 0<B := zero_lt_one.trans_le hB
  have hhc : 0<hc (scH N) N := by unfold hc scH scD scW powScale; positivity
  have ha : 0<a := div_pos hhc hB'
  have hr := (contact_step_scales N (by omega)).2.2.2.2.1
  have hG0 : 0≤G := by dsimp [G]; positivity
  have hp : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have hwin (j : Fin n) := contact_window_start a (t j) ha (ht j).1
  have hcount : ((Finset.univ.image s).card:ℝ)≤1+tf/a :=
    contact_window_card a tf ha htf t ht
  have hsTime (u : ℝ) (hu : u∈Finset.univ.image s) : u∈Icc 0 tf := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨(hwin j).1,(hwin j).2.1.trans (ht j).2⟩
  let F := fun j i u=>contactGateFactor B V₀ V₁ (contactRPlus N) t y j (u,γ u i)
  have hFiber (u : ℝ) (i : Fin N) :
    ∑ j∈Finset.univ.filter (fun j=>s j=u),F j i u≤G :=
    contact_gate_insertion_fiber (by omega : 1≤N) hL hn B V₀ V₁ a (contactRPlus N) M hr hM v₀ hclass
      s t y (fun j=>(hwin j).2) hTube u (γ u i).1 (γ u i).2
  have hmu : 1≤muPlus (scH N) N := by unfold muPlus; exact le_add_of_nonneg_right (div_nonneg (by unfold scH powScale; positivity) hhc.le)
  have hmu0 : 0≤muPlus (scH N) N := by linarith
  change ∑ j : Fin n,∑ i∈U,F j i (s j) ≤ _
  by_cases hlow : B=1
  · have he := contact_insertion_low U s F G (fun u hu i hi=>hFiber u i)
    have hcount' : ((Finset.univ.image s).card:ℝ)≤muPlus (scH N) N := by
      unfold muPlus a at *
      rw [hlow,div_one] at hcount
      exact hcount.trans (add_le_add_right (div_le_div_of_nonneg_right hth hhc.le) _)
    calc
      _ ≤ ((Finset.univ.image s).card:ℝ)*U.card*G := he
      _ ≤ muPlus (scH N) N*(CR*likelihoodScale N)*G :=
        mul_le_mul_of_nonneg_right (mul_le_mul hcount' hU (by positivity) hmu0) hG0
      _ ≤ _ := by
        unfold pPlus
        have hh : CR≤CR+2*Cs := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hh (show 0≤G*likelihoodScale N*muPlus (scH N) N by positivity)]
  · have hV0 : V₀/B=logScale N^2/2 := by
      rcases hclass with ⟨hb,_,_,_⟩|⟨V,hV,hb,hv0,hv1,_,_⟩
      · exact (hlow hb).elim
      · rw [hb,hv0]
        have hV' : 0<V := by nlinarith
        field_simp
    have hL2 : 1≤logScale N^2 := by nlinarith
    have hV0' : V₀=B*(logScale N^2/2) := by rw [mul_comm]; exact (div_eq_iff hB'.ne').mp hV0
    have hV0pos : 0<V₀ := by rw [hV0']; positivity
    have hV0half : logScale N^2/2≤V₀ := by rw [hV0']; exact le_mul_of_one_le_left (by positivity) hB
    let Fast := fun u=>Finset.univ.filter (fun i : Fin N=>V₀≤‖(γ u i).2‖)
    have hfast (u : ℝ) (hu : u∈Finset.univ.image s) : ((Fast u).card:ℝ)≤2*Cs*likelihoodScale N/B := by
      have hsub : Fast u⊆Finset.univ.filter (fun i=>logScale N^2/2≤‖(γ u i).2‖) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hV0half.trans (Finset.mem_filter.mp hi).2⟩
      have hsum : V₀*(Fast u).card≤Cs*likelihoodScale N := by
        calc
          _ = ∑ _i∈Fast u,V₀ := by simp [nsmul_eq_mul,mul_comm]
          _ ≤ ∑ i∈Fast u,(1+‖(γ u i).2‖) := Finset.sum_le_sum fun i hi=>by
            have h := (Finset.mem_filter.mp hi).2
            linarith
          _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=>by positivity)).trans (hFast u (hsTime u hu))
      have hV0B : B/2≤V₀ := by rw [hV0']; nlinarith
      have h2 : B/2*(Fast u).card≤Cs*likelihoodScale N :=
        (mul_le_mul_of_nonneg_right hV0B (by positivity)).trans hsum
      apply (le_div_iff₀ hB').mpr
      linarith
    let Tail := 729*logScale N^6*Real.exp (-(logScale N^2/4))
    have hTail : 0≤Tail := by unfold Tail; positivity
    have hslow (u : ℝ) (hu : u∈Finset.univ.image s) (i : Fin N) (hi : i∈U)
        (hifast : i∉Fast u) (j : Fin n) (hj : s j=u) : F j i u≤Tail := by
      have hv : ‖(γ u i).2‖<V₀ := by simpa [Fast] using hifast
      have htail := contactEnvelope_tail N (by linarith) B V₀ V₁ v₀ (γ u i).2 hclass (Or.inl hv)
      change contactEnvelope B V₀ V₁ (γ u i).2 * contact_spatial (contactRPlus N) (t j) (y j) u (γ u i)≤Tail
      exact (mul_le_of_le_one_right (contact_speed_scaled_nonneg _ _ _ _)
        (cbBetaVec_le_one _)).trans htail
    have hIns := contact_insertion_high U s F Fast G Tail (2*Cs*likelihoodScale N/B) hG0 hTail
      hfast (fun u hu i hi=>hFiber u i) hslow
    have hcount' : ((Finset.univ.image s).card:ℝ)≤B*muPlus (scH N) N := by
      refine hcount.trans ?_
      unfold a muPlus
      rw [div_div_eq_mul_div]
      have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hth hB'.le) hhc.le
      calc
        _ ≤ B+scH N*B/hc (scH N) N := add_le_add hB hh
        _ = _ := by ring
    have hnexp : (n:ℝ)*Real.exp (-(logScale N^2/4))≤1 :=
      (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans (contact_log_tail N (by omega) hL)
    have hTailG : Tail*(n:ℝ)≤G := by
      unfold Tail G
      have he : (729*logScale N^6*Real.exp (-(logScale N^2/4)))*(n:ℝ) =
        729*logScale N^6*((n:ℝ)*Real.exp (-(logScale N^2/4))) := by ring
      rw [he]
      refine (mul_le_of_le_one_right (by positivity) hnexp).trans ?_
      have hp6 : 1≤logScale N^6 := one_le_pow₀ hL1
      nlinarith [mul_le_mul_of_nonneg_right hM (show 0≤logScale N^12 by positivity),sq_nonneg (logScale N^6)]
    have hmain : ((Finset.univ.image s).card:ℝ)*(G*(2*Cs*likelihoodScale N/B)) ≤
      G*(2*Cs)*likelihoodScale N*muPlus (scH N) N := by
      refine (mul_le_mul_of_nonneg_right hcount' (by positivity)).trans_eq ?_
      field_simp
    have hrest : Tail*(U.card:ℝ)*(n:ℝ)≤G*CR*likelihoodScale N*muPlus (scH N) N := by
      calc
        _ = (Tail*(n:ℝ))*U.card := by ring
        _ ≤ G*U.card := mul_le_mul_of_nonneg_right hTailG (by positivity)
        _ ≤ G*(CR*likelihoodScale N) := mul_le_mul_of_nonneg_left hU hG0
        _ ≤ G*(CR*likelihoodScale N)*muPlus (scH N) N := le_mul_of_one_le_right (by positivity) hmu
        _ = _ := by ring
    have hIns' : ∑ j : Fin n,∑ i∈U,F j i (s j) ≤
      G*(2*Cs)*likelihoodScale N*muPlus (scH N) N+G*CR*likelihoodScale N*muPlus (scH N) N := by
      exact hIns.trans (add_le_add hmain (by simpa only [Fintype.card_fin] using hrest))
    refine hIns'.trans_eq ?_
    unfold pPlus
    ring

end ChaosF.Proofs
