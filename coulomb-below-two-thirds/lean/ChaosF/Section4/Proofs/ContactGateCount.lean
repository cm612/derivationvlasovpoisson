module
public import ChaosF.Section4.Proofs.ContactGateEndpoint

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory S4
set_option backward.isDefEq.respectTransparency false

/-- The signed_scalar conclusion at a given physical block, with the
constants of that theorem. Kept explicit until the independent stress
rescaling supplies the uniform assertion. -/
def ContactScalarInput {N : ℕ} (ζ : ℝ→ℝ) (P : Work.Pars) (U : Finset (Fin N))
    (γ : ℝ→Config N) (tf C δ : ℝ) : Prop :=
  ∀ (g : ℝ→Phase→ℝ) (J : Finset ℝ) (Cg : ℝ), Work.Test tf g J →
    (∀ u∈Icc 0 tf,∀ x v,Work.Box N 6 x v →
      ‖Work.Hg g u x v‖+P.U*‖iteratedFDeriv ℝ 3 (fun v=>g u (x,v)) v‖≤Cg) →
    |Work.Zv ζ P U (fun _=>0) γ tf g| ≤ (N:ℝ)^δ*Cg*Work.gain P N +
      C*(Work.pairs (Sparse.members U (fun _=>0)) tf (fun u i l=>
        Work.s P N^2*Sparse.mu (‖(γ u i).1-(γ u l).1‖/P.ε)*‖Work.DHg g u (γ u l).1 (γ u l).2‖)+
      ∑ u∈J,∑ i∈Sparse.members U (fun _=>0) u,∑ l∈(Sparse.members U (fun _=>0) u).filter (fun l=>i<l),
        Work.s P N^2*Sparse.mu (‖(γ u i).1-(γ u l).1‖/P.ε)*‖Work.jump g u (γ u l).1 (γ u l).2‖)

/-- Complete deterministic count for all the contacts in one gated test.
The only analytic proof parameter is sel:signed, stated explicitly
above. The insertion charge and the integrated price and exterior
charge stay visible for the subsequent scale/probability assembly. -/
theorem contact_gate_count {n N : ℕ} (hN : 1≤N) (hL : 40≤logScale N)
    (hn : (n:ℝ)≤(N:ℝ)^10)
    (ζ : ℝ→ℝ) (hζ : Cutoff ζ) (P : Work.Pars) (hε : 0<P.ε) (hW : 0≤P.U)
    (tf C δ : ℝ) (htf : 0≤tf) (hC : 0≤C) (γ : ℝ→Config N)
    (hS : Sparse.IsSystem ζ P.ε Finset.univ 0 tf γ (fun _ _=>0))
    (U : Finset (Fin N)) (hcard : (U.card:ℝ)≤P.k)
    (hScalar : ContactScalarInput ζ P U γ tf C δ)
    (B V₀ V₁ a r M : ℝ) (ha : 0≤a) (hr : 0<r) (hM : 1≤M) (v₀ : Pos)
    (hclass : SpeedClass N B V₀ V₁ v₀)
    (s t : Fin n→ℝ) (y : Fin n→Pos) (hT : ContactTubes t y a (20*r) M V₀ V₁)
    (hwin : ∀ j,0≤s j ∧ s j≤t j ∧ t j≤tf ∧ t j-s j≤a)
    (i : Fin n→Fin N)
    (hcontact : ∀ j,i j∈U ∧ ‖(γ (t j) (i j)).1-y j‖≤3*r ∧ SpeedClass N B V₀ V₁ (γ (t j) (i j)).2)
    (hsmall : C*Work.s P N^2*P.k*(6/B+6*(a/r))^2≤1/2) :
    let F := contactGateFactor B V₀ V₁ r t y
    let G := 21168*M*logScale N^12
    let A := 6/B
    let L := a/r
    let K := A+6*L
    let X := (36*L+6*A)*r⁻¹
    let D := 72*r⁻¹*L+12*r⁻¹*A
    (n:ℝ) ≤ Real.exp 18 * (3*contactEndpoint U γ F s +
      2*((N:ℝ)^δ*(K^2*G+P.U*(K^3*G))*Work.gain P N +
        (C*(D*G)+8*(X*G))*(∫ u in (0:ℝ)..tf,contactPriceSum P.ε U γ u) +
        (K*G)*(∫ u in (0:ℝ)..tf,contactExtSum ζ P.ε U γ u))) := by
  intro F G A L K X D
  let g := contact_test s t F
  let J := Finset.univ.image s ∪ Finset.univ.image t
  have hb := contact_gate_bounds hN hL hn B V₀ V₁ a r M tf ha hr hM v₀ hclass s t y hT hwin
  have hB : 0<B := zero_lt_one.trans_le (contact_speed_parameters N (by linarith) B V₀ V₁ v₀ hclass).1
  have hK : 0≤K := by dsimp [K,A,L]; positivity
  have hXG : 0≤X*G := by dsimp [X,A,L,G]; positivity
  have hCg : ∀ u∈Icc 0 tf,∀ x v,Work.Box N 6 x v →
      ‖Work.Hg g u x v‖+P.U*‖iteratedFDeriv ℝ 3 (fun v=>g u (x,v)) v‖≤K^2*G+P.U*(K^3*G) := by
    intro u hu x v hv
    rw [contact_Hg_norm]
    exact add_le_add (hb.velocity 2 (by omega) u x v)
      (mul_le_mul_of_nonneg_left (hb.velocity 3 le_rfl u x v) hW)
  have hSigned := hScalar g J (K^2*G+P.U*(K^3*G)) hb.test hCg
  have hAg : ∀ u∈Icc 0 tf,∀ i∈U,‖Work.Ag g u (γ u i).1 (γ u i).2‖≤K*G := by
    intro u hu i hi
    have h := hb.velocity 1 (by omega) u (γ u i).1 (γ u i).2
    simpa [Work.Ag,norm_iteratedFDeriv_one] using h
  have hLip : ∀ u∈Icc 0 tf,∀ i∈U,∀ j∈U,
    ‖Work.Ag g u (γ u i).1 (γ u i).2-Work.Ag g u (γ u j).1 (γ u i).2‖≤X*G*‖(γ u i).1-(γ u j).1‖ := by
    intro u hu i hi j hj
    have hdiff : Differentiable ℝ (fun x=>Work.Ag g u x (γ u i).2) := by
      have he : (fun x=>Work.Ag g u x (γ u i).2) =
        fun x=>Work.Ag (fun w z=>∑ j∈contactRight s t u,F j (w,z)) u x (γ u i).2 := by
        funext x; unfold Work.Ag; rfl
      rw [he]
      let G' : ℝ×Phase→ℝ := fun p=>∑ j∈contactRight s t u,F j p
      have hG' : ContDiff ℝ (⊤ : ℕ∞) G' := ContDiff.sum fun j _=>hb.smooth j
      exact (contact_Ag_fun_smooth G' hG' u (γ u i).2).differentiable (by simp)
    exact contact_Ag_spatial_lip g u (γ u i).2 (X*G)
      (max ‖(γ u i).1‖ ‖(γ u j).1‖) hdiff (fun x _=>hb.spatial u x (γ u i).2)
      (le_max_left _ _) (le_max_right _ _)
  have hD : ∀ u∈Icc 0 tf,u∉J → ∀ l∈U,‖Work.DHg g u (γ u l).1 (γ u l).2‖≤D*G :=
    fun u hu hj l hl=>hb.transport u hj _ _
  have hDjump : ∀ u∈J,∀ i∈U,∀ j∈(contactRight s t u \ contactLeft s t u)∪(contactLeft s t u \ contactRight s t u),
      ‖iteratedFDeriv ℝ 2 (fun v=>F j (u,((γ u i).1,v))) (γ u i).2‖≤K^2*F j (u,γ u i) :=
    fun u hu i hi j hj=>hb.jump u (γ u i).1 (γ u i).2 j hj
  have hBal := contact_gate_work_balance ζ hζ P.ε hε tf htf γ hS U s t y B V₀ V₁ r
    (fun j=>⟨(hwin j).1,(hwin j).2.1,(hwin j).2.2.1⟩)
  have hf : contactEndpoint U γ F t-contactEndpoint U γ F s ≤
      (∫ u in (0:ℝ)..tf,contactFullPart ζ P.ε U γ g u)+0 := by simpa using hBal.le
  have hb' := contact_selection_bound ζ hζ P hε U γ tf htf hS s t F hb.smooth hb.positive J hb.test.jumps hcard
    (K*G) (X*G) (D*G) C ((N:ℝ)^δ*(K^2*G+P.U*(K^3*G))*Work.gain P N) (K^2) 0
    hXG hC (sq_nonneg K) hsmall hAg hLip hD (fun u hu i hi j hj=>hDjump u hu i hi j (by simpa only [Finset.mem_union,Finset.mem_sdiff] using hj)) hf hSigned
  have hlow := contact_gate_endpoint_lower (by linarith : 1≤logScale N) B V₀ V₁ r hr t y γ U i hcontact
  calc
    _ = Real.exp 18*(Real.exp (-18)*(n:ℝ)) := by rw [← mul_assoc,← Real.exp_add]; norm_num
    _ ≤ Real.exp 18*contactEndpoint U γ F t := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simpa using hb'

end ChaosF.Proofs
