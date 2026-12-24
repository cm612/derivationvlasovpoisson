module
public import ChaosF.Barrier.Flow.Energy
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section
namespace ChaosF.BarrierProofs
open CoulombCutoff MeasureTheory Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

theorem bf_potential_lower (k : ℝ→ℝ) (η B : ℝ) (hη : η≤1) (hk0 : ∀ r,0≤k r)
    (hB0 : 0≤B) (hB : ∀ r≥1,k r*r≤B)
    (hc : Continuous (fun s=>k (max η (Real.sqrt s)))) (x : Pos) :
    -(B/2)*‖x‖^2≤bf_potential k η x := by
  unfold bf_potential
  by_cases h : ‖x‖^2≤1
  · have hh := intervalIntegral.integral_nonneg_of_forall (μ:=volume) (f:=fun s=>k (max η (Real.sqrt s))) h (fun s=>hk0 _)
    nlinarith [mul_nonneg hB0 (sq_nonneg ‖x‖)]
  · have h' : 1≤‖x‖^2 := by linarith
    have hb (s : ℝ) (hs : s∈Icc (1:ℝ) (‖x‖^2)) : k (max η (Real.sqrt s))≤B := by
      have hr : 1≤Real.sqrt s := by
        simpa using Real.sqrt_le_sqrt hs.1
      rw [max_eq_right (hη.trans hr)]
      have hh : k (Real.sqrt s)≤k (Real.sqrt s)*Real.sqrt s := by
        simpa using mul_le_mul_of_nonneg_left hr (hk0 (Real.sqrt s))
      exact hh.trans (hB _ hr)
    have hh := intervalIntegral.integral_mono_on (μ:=volume) h'
      (hc.intervalIntegrable 1 (‖x‖^2)) (continuous_const.intervalIntegrable _ _) hb
    rw [intervalIntegral.integral_const,smul_eq_mul] at hh
    rw [intervalIntegral.integral_symm 1 (‖x‖^2)]
    nlinarith

theorem bf_potential_upper (k : ℝ→ℝ) (η δ B : ℝ) (hδ : 0<δ) (hηδ : η≤δ)
    (hk0 : ∀ r,0≤k r) (hB0 : 0≤B) (hB : ∀ r≥δ,k r*r≤B)
    (hc : Continuous (fun s=>k (max η (Real.sqrt s)))) (x : Pos) (hx : δ≤‖x‖) :
    bf_potential k η x≤B/(2*δ) := by
  unfold bf_potential
  by_cases h : 1≤‖x‖^2
  · rw [intervalIntegral.integral_symm 1 (‖x‖^2)]
    have hh := intervalIntegral.integral_nonneg_of_forall (μ:=volume) (f:=fun s=>k (max η (Real.sqrt s))) h (fun s=>hk0 _)
    have h0 : 0≤B/(2*δ) := by positivity
    linarith
  · have h' : ‖x‖^2≤1 := by linarith
    have hb (s : ℝ) (hs : s∈Icc (‖x‖^2) 1) : k (max η (Real.sqrt s))≤B/δ := by
      have hr : δ≤Real.sqrt s := hx.trans (by simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hs.1)
      rw [max_eq_right (hηδ.trans hr)]
      exact (le_div_iff₀ hδ).mpr ((mul_le_mul_of_nonneg_left hr (hk0 _)).trans (hB _ hr))
    have hh := intervalIntegral.integral_mono_on (μ:=volume) h'
      (hc.intervalIntegrable (‖x‖^2) 1) (continuous_const.intervalIntegrable _ _) hb
    rw [intervalIntegral.integral_const,smul_eq_mul] at hh
    have hh' : (1-‖x‖^2)*(B/δ)≤B/δ := by
      nlinarith [mul_nonneg (sq_nonneg ‖x‖) (div_nonneg hB0 hδ.le)]
    calc (1/2:ℝ)*∫ s in ‖x‖^2..1,k (max η (Real.sqrt s)) ≤ (1/2:ℝ)*(B/δ) := by linarith
      _=_ := by ring

theorem bf_energy_initial_upper {N : ℕ} (k : ℝ→ℝ) (η δ B R : ℝ) (hN : 1≤N)
    (hδ : 0<δ) (hηδ : η≤δ) (hk0 : ∀ r,0≤k r) (hB0 : 0≤B) (hB : ∀ r≥δ,k r*r≤B)
    (hc : Continuous (fun s=>k (max η (Real.sqrt s)))) (Z : Config N)
    (hR : 0≤R) (hZ : ∀ i,‖(Z i).2‖≤R)
    (hsep : ∀ i j : Fin N,i≠j→δ≤‖(Z i).1-(Z j).1‖) :
    bf_energy k η Z≤(N:ℝ)*R^2/2+(N:ℝ)*B/(4*δ) := by
  classical
  have hnv : 0<(N:ℝ) := by exact_mod_cast hN
  have hs : ∑ i,‖(Z i).2‖^2≤(N:ℝ)*R^2 := by
    calc _≤∑ _i : Fin N,R^2 := Finset.sum_le_sum fun i _=>by nlinarith [hZ i,norm_nonneg (Z i).2]
      _=_ := by simp
  have hp : (∑ i : Fin N,∑ j : Fin N,if i=j then 0 else bf_potential k η ((Z i).1-(Z j).1))≤
      (N:ℝ)^2*(B/(2*δ)) := by
    calc _≤∑ _i : Fin N,∑ _j : Fin N,B/(2*δ) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          split_ifs with hij
          · positivity
          · exact bf_potential_upper k η δ B hδ hηδ hk0 hB0 hB hc _ (hsep i j hij)
      _=_ := by simp;ring
  unfold bf_energy
  have h1 := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤1/2)
  have h2 := mul_le_mul_of_nonneg_left hp (by positivity : 0≤(N:ℝ)⁻¹/2)
  calc _≤(1/2:ℝ)*((N:ℝ)*R^2)+((N:ℝ)⁻¹/2)*((N:ℝ)^2*(B/(2*δ))) := add_le_add h1 h2
    _=_ := by field_simp;ring

theorem bf_energy_lower {N : ℕ} (k : ℝ→ℝ) (η B : ℝ) (hN : 1≤N)
    (hη : η≤1) (hk0 : ∀ r,0≤k r) (hB0 : 0≤B) (hB : ∀ r≥1,k r*r≤B)
    (hc : Continuous (fun s=>k (max η (Real.sqrt s)))) (Z : Config N) :
    (1/2:ℝ)*∑ i,‖(Z i).2‖^2 - B*∑ i,‖(Z i).1‖^2≤bf_energy k η Z := by
  classical
  have hnv : 0<(N:ℝ) := by exact_mod_cast hN
  have hu (i j : Fin N) :
      -B*(‖(Z i).1‖^2+‖(Z j).1‖^2)≤(if i=j then 0 else bf_potential k η ((Z i).1-(Z j).1)) := by
    split_ifs with hij
    · have hh : 0≤B*(‖(Z i).1‖^2+‖(Z j).1‖^2) := by positivity
      linarith
    · have hh : ‖(Z i).1-(Z j).1‖^2≤2*(‖(Z i).1‖^2+‖(Z j).1‖^2) := by
        have h := norm_sub_le (Z i).1 (Z j).1
        nlinarith [sq_nonneg (‖(Z i).1‖-‖(Z j).1‖),norm_nonneg ((Z i).1-(Z j).1)]
      calc _≤-(B/2)*‖(Z i).1-(Z j).1‖^2 := by nlinarith [mul_le_mul_of_nonneg_left hh hB0]
        _≤_ := bf_potential_lower k η B hη hk0 hB0 hB hc _
  have hsum : (-2*B*(N:ℝ))*(∑ i,‖(Z i).1‖^2)≤
      ∑ i : Fin N,∑ j : Fin N,if i=j then 0 else bf_potential k η ((Z i).1-(Z j).1) := by
    calc _=∑ i : Fin N,∑ j : Fin N,-B*(‖(Z i).1‖^2+‖(Z j).1‖^2) := by
          simp_rw [mul_add,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
          try simp_rw [←Finset.mul_sum]
          try simp_rw [←Finset.sum_mul]
          ring
      _≤_ := Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hu i j
  unfold bf_energy
  have hs := mul_le_mul_of_nonneg_left hsum (by positivity : 0≤(N:ℝ)⁻¹/2)
  have he : (N:ℝ)⁻¹/2*((-2*B*(N:ℝ))*(∑ i,‖(Z i).1‖^2))=-B*∑ i,‖(Z i).1‖^2 := by
    field_simp
  rw [he] at hs
  linarith

theorem bf_gronwall_abs (F F' : ℝ→ℝ) (C H : ℝ) (hC : 0≤C) (hH : 0≤H)
    (hF : ∀ t,0≤F t) (hder : ∀ t,HasDerivAt F (F' t) t)
    (hbound : ∀ t,|F' t|≤C*F t) (h0 : F 0≤H) (t : ℝ) :
    F t≤H*Real.exp (C*|t|) := by
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun t=>(hder t).continuousAt
  by_cases ht : 0≤t
  · have h := norm_le_gronwallBound_of_norm_deriv_right_le (a:=0) (b:=t) (K:=C) (ε:=0) (δ:=H)
      hf.continuousOn (fun s _=>(hder s).hasDerivWithinAt)
      (by rw [Real.norm_of_nonneg (hF 0)];exact h0)
      (fun s _=>by rw [Real.norm_eq_abs,Real.norm_of_nonneg (hF s),add_zero];exact hbound s) t ⟨ht,le_rfl⟩
    simpa [Real.norm_of_nonneg (hF t),gronwallBound_ε0,abs_of_nonneg ht] using h
  · have ht' : 0≤-t := by linarith
    let G := fun s : ℝ=>F (-s)
    have hG (s : ℝ) : HasDerivAt G (-F' (-s)) s := by
      simpa [G,Function.comp_def] using (hder (-s)).comp s ((hasDerivAt_id s).neg)
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (a:=0) (b:=-t) (K:=C) (ε:=0) (δ:=H)
      (hf.comp continuous_neg).continuousOn (fun s _=>(hG s).hasDerivWithinAt)
      (by show ‖G 0‖≤H;simpa [G,Real.norm_of_nonneg (hF 0)] using h0)
      (fun s _=>by change ‖-F' (-s)‖≤C*‖F (-s)‖+0;rw [Real.norm_eq_abs,abs_neg,Real.norm_of_nonneg (hF (-s)),add_zero];exact hbound (-s))
      (-t) ⟨ht',le_rfl⟩
    simpa [G,Real.norm_of_nonneg (hF t),gronwallBound_ε0,abs_of_nonpos (by linarith : t≤0)] using h

theorem bf_uniform_flow_bounds (K : Pos→Pos) (k : ℝ→ℝ) (hk0 : ∀ r,0≤k r) (hk : ∀ x,K x=k ‖x‖ • x)
    (hK : ChaosF.General.FlowKernel K) (N : ℕ) (hN : 1≤N) (δ R m : ℝ)
    (hδ : 0<δ) (hR : 0≤R) (hm : 0≤m) :
    ∃ S : ℝ,0≤S ∧ ∀ η : ℝ,0<η→η≤min δ 1→∀ Φ : ℝ→Config N→Config N,
      IsFlow (particleField (bf_regKernel k η)) Φ → ∀ Z : Config N,
      (∀ i,‖(Z i).1‖≤R ∧ ‖(Z i).2‖≤R) →
      (∀ i j : Fin N,i≠j→δ≤‖(Z i).1-(Z j).1‖) →
      ∀ t,|t|≤m→∀ i,‖(Φ t Z i).1‖≤S ∧ ‖(Φ t Z i).2‖≤S := by
  obtain ⟨⟨B₁,hB₁,hB1⟩,_⟩ := bf_amplitude K k hk0 hk hK 1 one_pos
  obtain ⟨⟨Bδ,hBδ,hBd⟩,_⟩ := bf_amplitude K k hk0 hk hK δ hδ
  let Ebar := (N:ℝ)*R^2/2+(N:ℝ)*Bδ/(4*δ)
  have hEbar : 0≤Ebar := by dsimp [Ebar];positivity
  let C := 1+2*Ebar+2*B₁
  have hC : 0≤C := by dsimp [C];positivity
  let Hbar := (1+(N:ℝ)*R^2)*Real.exp (C*m)
  have hHbar : 0≤Hbar := by dsimp [Hbar];positivity
  let S := Real.sqrt Hbar+Real.sqrt (2*Ebar+2*B₁*Hbar)
  refine ⟨S,by dsimp [S];positivity,?_⟩
  intro η hη hηb Φ hΦ Z hZ hsep t ht i
  have hηδ := hηb.trans (min_le_left _ _)
  have hη1 := hηb.trans (min_le_right _ _)
  have hc := bf_radial_coeff_continuous K k hk0 hk hK η hη
  have hEI : bf_energy k η Z≤Ebar :=
    bf_energy_initial_upper k η δ Bδ R hN hδ hηδ hk0 hBδ (fun r hr=>(hBd r hr).2) hc Z hR (fun j=>(hZ j).2) hsep
  let H (s : ℝ) := 1+∑ j,‖(Φ s Z j).1‖^2
  let V (s : ℝ) := ∑ j,‖(Φ s Z j).2‖^2
  let dH (s : ℝ) := ∑ j,2*inner ℝ (Φ s Z j).1 (Φ s Z j).2
  have hV (s : ℝ) : V s≤2*Ebar+2*B₁*(H s-1) := by
    have he := bf_energy_conserved k η hc Φ hΦ Z s
    have hl := bf_energy_lower k η B₁ hN hη1 hk0 hB₁ (fun r hr=>(hB1 r hr).2) hc (Φ s Z)
    dsimp [V,H]
    linarith
  have hHP (s : ℝ) : 0≤∑ j,‖(Φ s Z j).1‖^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hH (s : ℝ) : 0≤H s := by dsimp [H];linarith [hHP s]
  have hH1 (s : ℝ) : 1≤H s := by dsimp [H];linarith [hHP s]
  have hdH (s : ℝ) : HasDerivAt H (dH s) s := by
    have h := (HasDerivAt.sum (fun j (_ : j∈Finset.univ)=>(bf_path_derivs hΦ Z j s).1.norm_sq)).const_add (1:ℝ)
    simpa [H,dH,Finset.sum_apply] using h
  have hdBound (s : ℝ) : |dH s|≤C*H s := by
    have hterm (j : Fin N) : |2*inner ℝ (Φ s Z j).1 (Φ s Z j).2|≤‖(Φ s Z j).1‖^2+‖(Φ s Z j).2‖^2 := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      have h := abs_real_inner_le_norm ((Φ s Z j).1) ((Φ s Z j).2)
      nlinarith [sq_nonneg (‖(Φ s Z j).1‖-‖(Φ s Z j).2‖)]
    calc |dH s|≤∑ j,|2*inner ℝ (Φ s Z j).1 (Φ s Z j).2| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ j,(‖(Φ s Z j).1‖^2+‖(Φ s Z j).2‖^2) := Finset.sum_le_sum fun j _=>hterm j
      _=H s-1+V s := by simp [H,V,Finset.sum_add_distrib]
      _≤C*H s := by dsimp [C];nlinarith [hV s,mul_le_mul_of_nonneg_left (hH1 s) hEbar,mul_nonneg hB₁ (hH s)]
  have hH0 : H 0≤1+(N:ℝ)*R^2 := by
    dsimp [H];simp only [hΦ.zero]
    apply add_le_add_right
    calc _≤∑ _j : Fin N,R^2 := Finset.sum_le_sum fun j _=>by nlinarith [(hZ j).1,norm_nonneg (Z j).1]
      _=_ := by simp
  have hHt : H t≤Hbar := (bf_gronwall_abs H dH C (1+(N:ℝ)*R^2) hC (by positivity) hH hdH hdBound hH0 t).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hC)) (by positivity))
  have hx2 : ‖(Φ t Z i).1‖^2≤Hbar := by
    have hh := Finset.single_le_sum (f:=fun j=>‖(Φ t Z j).1‖^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
    dsimp [H] at hHt
    linarith
  have hv2 : ‖(Φ t Z i).2‖^2≤2*Ebar+2*B₁*Hbar := by
    have hh : ‖(Φ t Z i).2‖^2≤V t := Finset.single_le_sum (f:=fun j=>‖(Φ t Z j).2‖^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
    nlinarith [hV t,mul_le_mul_of_nonneg_left hHt hB₁]
  have hx := Real.le_sqrt (norm_nonneg (Φ t Z i).1) hHbar |>.mpr hx2
  have hv := Real.le_sqrt (norm_nonneg (Φ t Z i).2) (by positivity : 0≤2*Ebar+2*B₁*Hbar) |>.mpr hv2
  exact ⟨hx.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)),hv.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))⟩

end ChaosF.BarrierProofs
