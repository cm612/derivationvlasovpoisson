module
public import ChaosF.Section4.Proofs.ContactStepInsertion

@[expose] public section
namespace ChaosF.Proofs
open Set Classical S4
set_option backward.isDefEq.respectTransparency false

theorem contact_log_tail_power (N d : ℕ) (hN : 1≤N) (hL : 4*(d:ℝ)≤logScale N) :
    (N:ℝ)^d * Real.exp (-(logScale N^2/4))≤1 := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have he : Real.exp ((d:ℝ)*logScale N)=(2*(N:ℝ))^d := by
    rw [Real.exp_nat_mul]
    unfold logScale RepulsiveChaos.logScale
    rw [Real.exp_log (by positivity)]
  have hneg : -(logScale N^2/4)≤-((d:ℝ)*logScale N) := by
    nlinarith [mul_nonneg (show 0≤logScale N-4*(d:ℝ) by linarith) (show 0≤logScale N by linarith)]
  calc
    _ ≤ (N:ℝ)^d*Real.exp (-((d:ℝ)*logScale N)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (by positivity)
    _ ≤ (2*(N:ℝ))^d*Real.exp (-((d:ℝ)*logScale N)) := by
      gcongr; linarith
    _ = _ := by rw [Real.exp_neg,he]; field_simp

/-- Instantaneous mass of the unweighted window over a fixed set;
the factor B from time differentiation is paid by the speed tail. -/
theorem contact_block_mass {N n : ℕ} (hN : 2≤N) (hL : 52≤logScale N)
    (hn : (n:ℝ)≤(N:ℝ)^10) (CR Cs : ℝ) (hCR : 1≤CR) (hCs : 0≤Cs)
    (U : Finset (Fin N)) (hU : (U.card:ℝ)≤CR*likelihoodScale N)
    (Z : Config N) (hFast : ∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(Z i).2‖),
      (1+‖(Z i).2‖)≤Cs*likelihoodScale N)
    (B V₀ V₁ M a r : ℝ) (hBmax : B≤(N:ℝ)^3) (hM : 1≤M) (hr : 0<r)
    (v₀ : Pos) (hclass : SpeedClass N B V₀ V₁ v₀)
    (t : Fin n→ℝ) (y : Fin n→Pos) (hTube : ContactTubes t y a (20*r) M V₀ V₁)
    (u : ℝ) (J : Finset (Fin n)) (hwin : ∀ j∈J,t j∈Icc u (u+a)) :
    B*(∑ i∈U,∑ j∈J,contactGateFactor B V₀ V₁ r t y j (u,Z i))≤
      (21168*M*logScale N^12)*(CR+2*Cs)*likelihoodScale N := by
  let G := 21168*M*logScale N^12
  let p := likelihoodScale N
  let F := fun i : Fin N=>∑ j∈J,contactGateFactor B V₀ V₁ r t y j (u,Z i)
  have hL1 : 1≤logScale N := by linarith
  have hp : 0≤p := by unfold p likelihoodScale; positivity
  have hG0 : 0≤G := by unfold G; positivity
  have hG (i : Fin N) : F i≤G := by
    have he := contact_envelope_sum (by omega : 1≤N) (by linarith : 40≤logScale N) hn B V₀ V₁ a r M hr hM v₀ hclass t y hTube u (Z i).1 (Z i).2 J
      (fun _=>1) (fun _ _=>⟨by norm_num,le_rfl⟩) (fun j hj _=>hwin j hj)
    simpa [F,G,contactGateFactor,contact_factor,contact_spatial,Finset.mul_sum] using he
  have hB : 1≤B := (contact_speed_parameters N hL1 B V₀ V₁ v₀ hclass).1
  have hB0 : 0<B := by linarith
  change B*(∑ i∈U,F i)≤G*(CR+2*Cs)*p
  by_cases hl : B=1
  · rw [hl,one_mul]
    calc
      _ ≤ ∑ _i∈U,G := Finset.sum_le_sum fun i _=>hG i
      _ = (U.card:ℝ)*G := by simp [nsmul_eq_mul]
      _ ≤ (CR*p)*G := mul_le_mul_of_nonneg_right hU hG0
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hG0 hp) hCs]
  have hV0 : V₀=B*(logScale N^2/2) := by
    rcases hclass with ⟨hb,_,_,_⟩|⟨V,hV,hb,hv0,hv1,_,_⟩
    · exact (hl hb).elim
    · rw [hb,hv0]; field_simp
  have hV0half : logScale N^2/2≤V₀ := by rw [hV0]; exact le_mul_of_one_le_left (by positivity) hB
  have hV0B : B/2≤V₀ := by
    rw [hV0]
    have hL2 : 1≤logScale N^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hL2 hB0.le]
  let Fast := Finset.univ.filter (fun i : Fin N=>V₀≤‖(Z i).2‖)
  have hfast : B*(Fast.card:ℝ)≤2*Cs*p := by
    have hsub : Fast⊆Finset.univ.filter (fun i=>logScale N^2/2≤‖(Z i).2‖) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hV0half.trans (Finset.mem_filter.mp hi).2⟩
    have hsum : V₀*(Fast.card:ℝ)≤Cs*p := by
      calc
        _ = ∑ _i∈Fast,V₀ := by simp [nsmul_eq_mul,mul_comm]
        _ ≤ ∑ i∈Fast,(1+‖(Z i).2‖) := Finset.sum_le_sum fun i hi=>by linarith [(Finset.mem_filter.mp hi).2]
        _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=>by positivity)).trans hFast
    linarith [mul_le_mul_of_nonneg_right hV0B (show 0≤(Fast.card:ℝ) by positivity)]
  have htail (i : Fin N) (hi : i∉Fast) : B*F i≤G := by
    have hv : ‖(Z i).2‖<V₀ := by simpa [Fast] using hi
    have he := contactEnvelope_tail N (by linarith) B V₀ V₁ v₀ (Z i).2 hclass (Or.inl hv)
    have ht : F i≤(n:ℝ)*(729*logScale N^6*Real.exp (-(logScale N^2/4))) := by
      calc
        _ ≤ ∑ _j∈J,(729*logScale N^6*Real.exp (-(logScale N^2/4))) := Finset.sum_le_sum fun j _=>
          (mul_le_of_le_one_right (contact_speed_scaled_nonneg _ _ _ _) (cbBetaVec_le_one _)).trans he
        _ = (J.card:ℝ)*(729*logScale N^6*Real.exp (-(logScale N^2/4))) := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (J.card_le_univ.trans_eq (Fintype.card_fin n))) (by positivity)
    have hbn : B*(n:ℝ)≤(N:ℝ)^13 := by rw [show (13:ℕ)=3+10 by norm_num,pow_add]; exact mul_le_mul hBmax hn (by positivity) (by positivity)
    have htail' : (B*(n:ℝ))*Real.exp (-(logScale N^2/4))≤1 :=
      (mul_le_mul_of_nonneg_right hbn (Real.exp_pos _).le).trans (contact_log_tail_power N 13 (by omega) (by norm_num; exact hL))
    calc
      _ ≤ B*((n:ℝ)*(729*logScale N^6*Real.exp (-(logScale N^2/4)))) := mul_le_mul_of_nonneg_left ht hB0.le
      _ = (729*logScale N^6)*((B*(n:ℝ))*Real.exp (-(logScale N^2/4))) := by ring
      _ ≤ 729*logScale N^6 := mul_le_of_le_one_right (by positivity) htail'
      _ ≤ G := by
        have hp6 : 1≤logScale N^6 := one_le_pow₀ hL1
        unfold G
        nlinarith [mul_le_mul_of_nonneg_right hM (sq_nonneg (logScale N^6)),sq_nonneg (logScale N^6)]
  calc
    _ = ∑ i∈U,B*F i := Finset.mul_sum _ _ _
    _ ≤ ∑ i∈U,((if i∈Fast then B*G else 0)+G) := Finset.sum_le_sum fun i hi=>by
      by_cases hf : i∈Fast
      · simp [hf]; exact (mul_le_mul_of_nonneg_left (hG i) hB0.le).trans (le_add_of_nonneg_right hG0)
      · simpa [hf] using htail i hf
    _ = ((U.filter (fun i=>i∈Fast)).card:ℝ)*(B*G)+(U.card:ℝ)*G := by
      rw [Finset.sum_add_distrib,←Finset.sum_filter]; simp [nsmul_eq_mul]
    _ ≤ (Fast.card:ℝ)*(B*G)+(CR*p)*G := by
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (show U.filter (fun i=>i∈Fast)⊆Fast from fun i hi=>(Finset.mem_filter.mp hi).2)) (by positivity))
        (mul_le_mul_of_nonneg_right hU hG0)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hfast hG0]

end ChaosF.Proofs
