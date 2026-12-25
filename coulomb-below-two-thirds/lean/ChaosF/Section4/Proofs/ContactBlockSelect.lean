module
public import ChaosF.Section4.Proofs.ContactBlockCharges
public import ChaosF.Section4.Proofs.ContactSelectionAsym
public import ChaosF.Section4.Proofs.ContactGateCount

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory S4
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

/-- Signed scalar selection on the whole block with the smooth
activation contribution included and the removal jump absorbed. -/
theorem contact_block_selection {N n : ℕ} (hN : 2≤N) (hL : 52≤logScale N)
    (hn : (n:ℝ)≤(N:ℝ)^10) (ζ : ℝ→ℝ) (hζ : Cutoff ζ)
    (P : Work.Pars) (hε : 0<P.ε) (hW : 0≤P.U)
    (tf C δ Cθ CR Cs : ℝ) (htf : 0≤tf) (hC : 0≤C) (hCθ : 0≤Cθ)
    (hθ' : ∀ x,|deriv contactActivation x|≤Cθ) (hCR : 1≤CR) (hCs : 0≤Cs)
    (γ : ℝ→Config N) (hS : Sparse.IsSystem ζ P.ε Finset.univ 0 tf γ (fun _ _=>0))
    (U : Finset (Fin N)) (hcard : (U.card:ℝ)≤P.k) (hk : P.k≤CR*likelihoodScale N)
    (hFast : ∀ u∈Icc 0 tf,∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(γ u i).2‖),
      (1+‖(γ u i).2‖)≤Cs*likelihoodScale N)
    (hScalar : ContactScalarInput ζ P U γ tf C δ)
    (B V₀ V₁ H r M : ℝ) (hBmax : B≤(N:ℝ)^3) (hH : 0<H) (hr : 0<r) (hM : 1≤M) (v₀ : Pos)
    (hclass : SpeedClass N B V₀ V₁ v₀)
    (t : Fin n→ℝ) (y : Fin n→Pos) (ht : ∀ j,t j∈Icc 0 tf)
    (hTube : ContactTubes t y (H/B) (20*r) M V₀ V₁)
    (i : Fin n→Fin N) (hc : ∀ j,i j∈U ∧ ‖(γ (t j) (i j)).1-y j‖≤3*r ∧ SpeedClass N B V₀ V₁ (γ (t j) (i j)).2)
    (hsmall : C*Work.s P N^2*P.k*(6/B)^2≤1/2) :
    let a := H/B
    let G := 21168*M*logScale N^12
    let A := 6/B
    let L := a/r
    let K := A+6*L
    let X := (36*L+6*A)*r⁻¹
    let D := Cθ/a*K^2+72*r⁻¹*L+12*r⁻¹*A
    (n:ℝ)≤Real.exp 18*2*((1+C*Work.s P N^2*P.k*K^2)*(G*P.k)+
      G*(CR+2*Cs)*likelihoodScale N*(Cθ*tf/H)+
      ((N:ℝ)^δ*(K^2*G+P.U*(K^3*G))*Work.gain P N+
        (C*(D*G)+8*(X*G))*(∫ u in (0:ℝ)..tf,contactPriceSum P.ε U γ u)+
        (K*G)*(∫ u in (0:ℝ)..tf,contactExtSum ζ P.ε U γ u))) := by
  intro a G A L K X D
  let s := contactBlockStart a t
  let θ := contactBlockTheta a t
  let F := contactBlockFactor B V₀ V₁ a r t y
  let g := contact_test s t F
  let J := Finset.univ.image s ∪ Finset.univ.image t
  have hB : 0<B := zero_lt_one.trans_le (contact_speed_parameters N (by linarith) B V₀ V₁ v₀ hclass).1
  have ha : 0<a := div_pos hH hB
  have hb := contact_block_bounds (by omega : 1≤N) (by linarith : 40≤logScale N) hn B V₀ V₁ a r M tf Cθ ha hr hM hCθ hθ' v₀ hclass t y ht hTube
  have hK : 0≤K := by dsimp [K,A,L]; positivity
  have hXG : 0≤X*G := by dsimp [X,A,L,G]; positivity
  have hCg : ∀ u∈Icc 0 tf,∀ x v,Work.Box N 6 x v →
      ‖Work.Hg g u x v‖+P.U*‖iteratedFDeriv ℝ 3 (fun v=>g u (x,v)) v‖≤K^2*G+P.U*(K^3*G) := by
    intro u hu x v hv
    rw [contact_Hg_norm]
    exact add_le_add (hb.velocity 2 (by omega) u x v) (mul_le_mul_of_nonneg_left (hb.velocity 3 le_rfl u x v) hW)
  have hSigned := hScalar g J (K^2*G+P.U*(K^3*G)) hb.test hCg
  have hAg : ∀ u∈Icc 0 tf,∀ i∈U,‖Work.Ag g u (γ u i).1 (γ u i).2‖≤K*G := by
    intro u hu i hi
    simpa [Work.Ag,norm_iteratedFDeriv_one] using hb.velocity 1 (by omega) u (γ u i).1 (γ u i).2
  have hLip : ∀ u∈Icc 0 tf,∀ i∈U,∀ j∈U,
    ‖Work.Ag g u (γ u i).1 (γ u i).2-Work.Ag g u (γ u j).1 (γ u i).2‖≤X*G*‖(γ u i).1-(γ u j).1‖ := by
    intro u hu i hi j hj
    have hdiff : Differentiable ℝ (fun x=>Work.Ag g u x (γ u i).2) := by
      have he : (fun x=>Work.Ag g u x (γ u i).2)=
        fun x=>Work.Ag (fun w z=>∑ j∈contactRight s t u,F j (w,z)) u x (γ u i).2 := by
        funext x; unfold Work.Ag; rfl
      rw [he]
      let G' : ℝ×Phase→ℝ := fun p=>∑ j∈contactRight s t u,F j p
      have hG' : ContDiff ℝ (⊤ : ℕ∞) G' := ContDiff.sum fun j _=>hb.smooth j
      exact (contact_Ag_fun_smooth G' hG' u (γ u i).2).differentiable (by simp)
    exact contact_Ag_spatial_lip g u (γ u i).2 (X*G) (max ‖(γ u i).1‖ ‖(γ u j).1‖)
      hdiff (fun x _=>hb.spatial u x (γ u i).2) (le_max_left _ _) (le_max_right _ _)
  have hD : ∀ u∈Icc 0 tf,u∉J → ∀ l∈U,‖Work.DHg g u (γ u l).1 (γ u l).2‖≤D*G :=
    fun u hu hj l hl=>hb.transport u hj _ _
  have hDp : ∀ u∈J,∀ i∈U,∀ j∈contactRight s t u \ contactLeft s t u,
      ‖iteratedFDeriv ℝ 2 (fun v=>F j (u,((γ u i).1,v))) (γ u i).2‖≤K^2*F j (u,γ u i) :=
    fun u _ i _ j hj=>hb.insert u (γ u i).1 (γ u i).2 j hj
  have hDm : ∀ u∈J,∀ i∈U,∀ j∈contactLeft s t u \ contactRight s t u,
      ‖iteratedFDeriv ℝ 2 (fun v=>F j (u,((γ u i).1,v))) (γ u i).2‖≤A^2*F j (u,γ u i) :=
    fun u _ i _ j hj=>hb.remove u (γ u i).1 (γ u i).2 j hj
  have hwin := contact_block_windows a tf ha t ht
  have hBal := contact_class_balance ζ hζ P.ε hε tf htf γ hS U s t y θ
    (fun j=>(contact_activation_scaled (t j) a ha).1) (contactEnvelope B V₀ V₁)
    (contact_speed_scaled_smooth _ _ _) r (fun j=>⟨(hwin j).1,(hwin j).2.1,(hwin j).2.2.1⟩)
  have hFree := contact_block_free_bound hN hL hn CR Cs hCR hCs ζ P.ε tf htf γ hS U (hcard.trans hk)
    hFast B V₀ V₁ M H r Cθ hBmax hM hr hH hCθ hθ' v₀ hclass t y ht hTube
  let Ef := G*(CR+2*Cs)*likelihoodScale N*(Cθ*tf/H)
  have hBalance : contactEndpoint U γ F t-contactEndpoint U γ F s≤
      (∫ u in (0:ℝ)..tf,contactFullPart ζ P.ε U γ g u)+Ef := by
    rw [show contactEndpoint U γ F t-contactEndpoint U γ F s =
      (∫ u in (0:ℝ)..tf,contactFullPart ζ P.ε U γ g u)+
        ∫ u in (0:ℝ)..tf,∑ i∈U,∑ j : Fin n,(Ico (s j) (t j)).indicator
          (fun u=>deriv (θ j) u*contactGateFactor B V₀ V₁ r t y j (u,γ u i)) u from hBal]
    exact add_le_add_right hFree _
  have hb' := contact_selection_bound_asym ζ hζ P hε U γ tf htf hS s t F hb.smooth hb.positive J hb.test.jumps hcard
    (K*G) (X*G) (D*G) C ((N:ℝ)^δ*(K^2*G+P.U*(K^3*G))*Work.gain P N) (K^2) (A^2) Ef
    hXG hC (sq_nonneg K) (sq_nonneg A) hsmall hAg hLip hD (fun u hu i hi j hj=>hDp u hu i hi j (by simpa only [Finset.mem_sdiff] using hj)) (fun u hu i hi j hj=>hDm u hu i hi j (by simpa only [Finset.mem_sdiff] using hj)) hBalance hSigned
  obtain ⟨hstart,hend⟩ := contact_block_endpoints (by omega : 1≤N) (by linarith : 40≤logScale N) hn B V₀ V₁ a r M tf ha hr hM v₀ hclass t y ht hTube γ U i hc
  have hstart' : contactEndpoint U γ F s≤G*P.k := hstart.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
  have hk0 : 0≤P.k := (Nat.cast_nonneg _).trans hcard
  have hfac : 0≤(1+C*Work.s P N^2*P.k*K^2) := by positivity
  calc
    _ = Real.exp 18*(Real.exp (-18)*(n:ℝ)) := by rw [←mul_assoc,←Real.exp_add]; norm_num
    _ ≤ Real.exp 18*contactEndpoint U γ F t := mul_le_mul_of_nonneg_left hend (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine hb'.trans ?_
      have h := mul_le_mul_of_nonneg_left hstart' hfac
      dsimp only [Ef] at *
      linarith only [h]
end ChaosF.Proofs
