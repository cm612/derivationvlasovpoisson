module
public import ChaosF.Section7.Proofs.SignedNearLogMargins
public import ChaosF.Section6.Proofs.CoarseScales

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs

set_option maxHeartbeats 800000 in
/-- Choose the two actual unscaled tree budgets, and pay the three
dimensionless concentration margins after multiplying by the physical
edge prefactor. The cut cost is also paid at both projection powers. -/
theorem signed_adaptive_near_budget_scale
    (Aₙ CΛ Cj c Cm : ℝ) (hAₙ : 0 ≤ Aₙ) (hCΛ : 0 ≤ CΛ) (hCj : 0 ≤ Cj)
    (hc : 0 ≤ c) (hCm : 0 ≤ Cm) (mΛ m mM : ℕ) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → 2 ≤ N → ∀ L : Restart N, L.Outer →
      let P := pPlus L.I.h N
      let x : ℝ := N
      let ℓ := logScale N
      let Γ := scGam N
      let Bp := charge N/scRf N^2
      let Wmin := x*scTau N^5*ff N
      let b := x^(-0.09:ℝ)
      ∀ Λ j n pc t M W₀ : ℝ, 0 ≤ Λ → Λ ≤ CΛ*ℓ^mΛ → 0 ≤ j → j ≤ Cj*ℓ^2 →
        0 ≤ n → n ≤ Aₙ*P*ℓ^(mΛ+4) → 0<pc → P ≤ pc → 1 ≤ pc →
        0 ≤ t → t ≤ Aₙ*P*ℓ^(mΛ+4) → 0 ≤ M → Bp*M ≤ Cm*ℓ^mM*W₀ → Wmin ≤ W₀ →
      let I := ((m:ℝ)+1)^2*Λ^m
      let D := 2*n*(m+1)*(((m:ℝ)+1)*Λ^m)/pc
      let W := 93312*M+2*n*I+W₀/Bp
      let B := 2*D+1
      let H := 3200*(j+1)*(c+1)
      0<W ∧ 0<B ∧ M+2*n*(m+1)*(((m:ℝ)+1)*Λ^m) ≤ W ∧
        93312*M ≤ W ∧ 2*D ≤ B ∧
        W₀ ≤ Bp*W ∧ Bp*W ≤ (93312*Cm+2)*ℓ^mM*W₀ ∧
        Γ^2*Bp*(j*(2*pc*D)) ≤ W₀ ∧
        t*H^2*Γ^2*(Bp*B) ≤ Bp*W ∧
        t*H^2*Γ*L.sq*b ≤ 1 ∧ t*H^2*Γ^2*L.I.h*b^2 ≤ 1 := by
  let I₀ := ((m:ℝ)+1)^2*CΛ^m
  let d := mΛ+4+mΛ*m
  let Cb := 4*Aₙ*I₀+1
  let Cₕ := 3200*(Cj+1)*(c+1)
  let C := 1+2*Aₙ*I₀+4*Cj*Aₙ*I₀+Aₙ*Cₕ^2*Cb
  have hI₀ : 0 ≤ I₀ := by unfold I₀; positivity
  have hCb : 0 ≤ Cb := by unfold Cb; positivity
  have hCₕ : 0 ≤ Cₕ := by unfold Cₕ; positivity
  have hC : 0<C := by unfold C; positivity
  let k := d+4+(mΛ+4)
  obtain ⟨N₀,hSmall⟩ := signed_near_log_margins C 1 hC (by norm_num) k
  refine ⟨N₀,?_⟩
  intro N hN₀ hN L hL
  dsimp only
  intro Λ j n pc t M W₀ hΛ hΛ' hj hj' hn hn' hpc hpc' hpc₁ ht ht' hM hM' hW₀
  let P := pPlus L.I.h N
  let x : ℝ := N
  let ℓ := logScale N
  let Γ := scGam N
  let Bp := charge N/scRf N^2
  let Wmin := x*scTau N^5*ff N
  let b := x^(-0.09:ℝ)
  let I := ((m:ℝ)+1)^2*Λ^m
  let D := 2*n*(m+1)*(((m:ℝ)+1)*Λ^m)/pc
  let W := 93312*M+2*n*I+W₀/Bp
  let B := 2*D+1
  let H := 3200*(j+1)*(c+1)
  have hx : 1 ≤ x := by change (1:ℝ) ≤ (N:ℝ); exact_mod_cast (show 1 ≤ N by omega)
  have hx₀ : 0<x := by linarith
  have hΓ : 1 ≤ Γ := by
    change 1 ≤ x^(108819*eta)
    exact Real.one_le_rpow hx (by norm_num [eta])
  have hΓ₀ : 0 ≤ Γ := by linarith
  have hΓ₂ : 1 ≤ Γ^2 := one_le_pow₀ hΓ
  have hℓ : 1 ≤ ℓ := (coarse_scale_bounds N hN).2.2.2.2.2.2.2.2.2.2.2.1
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hP : 0 ≤ P := by
    have hh : 0 ≤ L.I.h := by rw [hL.1]; unfold sch1 powScale; positivity
    unfold P pPlus muPlus ChaosF.hc scD scW powScale likelihoodScale
    positivity
  have hBp : 0<Bp := by unfold Bp charge scRf powScale; positivity
  have hmin : 0<Wmin := by unfold Wmin ff scRf scTau powScale; positivity
  have hW₀₀ : 0<W₀ := hmin.trans_le hW₀
  have hI : 0 ≤ I := by unfold I; positivity
  have hI' : I ≤ I₀*ℓ^(mΛ*m) := by
    calc
      _  ≤  ((m:ℝ)+1)^2*(CΛ*ℓ^mΛ)^m := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛ hΛ' _) (by positivity)
      _ = _ := by unfold I₀; rw [mul_pow,pow_mul]; ring
  have hnI : n*I ≤ (Aₙ*I₀)*P*ℓ^d := by
    calc
      _  ≤  (Aₙ*P*ℓ^(mΛ+4))*(I₀*ℓ^(mΛ*m)) :=
        mul_le_mul hn' hI' hI (by positivity)
      _ = _ := by unfold d; rw [pow_add]; ring
  have hD : D=2*n*I/pc := by unfold D I; ring
  have hD₀ : 0 ≤ D := by rw [hD]; positivity
  have hB₁ : 1 ≤ B := by unfold B; linarith
  have hB' : B ≤ Cb*ℓ^d := by
    have hd₁ : 1 ≤ ℓ^d := one_le_pow₀ hℓ
    have hdiv : n/pc ≤ Aₙ*ℓ^(mΛ+4) := by
      apply (div_le_iff₀ hpc).mpr
      exact hn'.trans (by
        rw [show Aₙ*P*ℓ^(mΛ+4)=(Aₙ*ℓ^(mΛ+4))*P by ring]
        gcongr)
    calc
      _ = 4*(n/pc)*I+1 := by unfold B; rw [hD]; ring
      _  ≤  4*(Aₙ*ℓ^(mΛ+4))*(I₀*ℓ^(mΛ*m))+ℓ^d := by gcongr
      _ = _ := by unfold Cb d; rw [pow_add]; ring
  have hH : 1 ≤ H := by unfold H; nlinarith [mul_nonneg hj hc]
  have hH₀ : 0 ≤ H := by linarith
  have hH' : H ≤ Cₕ*ℓ^2 := by
    have hl2 : 1 ≤ ℓ^2 := one_le_pow₀ hℓ
    have hj₁ : j+1 ≤ (Cj+1)*ℓ^2 := by linarith
    unfold H Cₕ
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj₁ (by norm_num))
      (show 0 ≤ c+1 by linarith)).trans_eq (by ring)
  have hcut : j*(2*pc*D)=4*j*(n*I) := by rw [hD]; field_simp; ring
  have hcut' : j*(2*pc*D) ≤ (4*Cj*Aₙ*I₀)*P*ℓ^(d+2) := by
    rw [hcut,pow_add]
    calc
      _  ≤  4*(Cj*ℓ^2)*((Aₙ*I₀)*P*ℓ^d) := by gcongr
      _ = _ := by ring
  have hlarge : t*H^2*B ≤ (Aₙ*Cₕ^2*Cb)*P*ℓ^(d+4+(mΛ+4)) := by
    calc
      _  ≤  Aₙ*P*ℓ^(mΛ+4)*(Cₕ*ℓ^2)^2*(Cb*ℓ^d) := by gcongr
      _ = _ := by rw [pow_add,pow_add]; ring
  have hLarge : t*H^2*B ≤ C*ℓ^(d+4+(mΛ+4))*P := by
    refine hlarge.trans ?_
    have hca : 0 ≤ 2*Aₙ*I₀ := by positivity
    have hcb : 0 ≤ 4*Cj*Aₙ*I₀ := by positivity
    have hc' : Aₙ*Cₕ^2*Cb ≤ C := by unfold C; linarith
    calc
      _  ≤  C*P*ℓ^(d+4+(mΛ+4)) := by gcongr
      _ = _ := by ring
  have hcut₀ : 0 ≤ j*(2*pc*D) := by positivity
  have hcutLarge : j*(2*pc*D) ≤ C*ℓ^k*P := by
    have hca : 0 ≤ 2*Aₙ*I₀ := by positivity
    have hcc : 0 ≤ Aₙ*Cₕ^2*Cb := by positivity
    have hcoef : 4*Cj*Aₙ*I₀ ≤ C := by unfold C; linarith
    calc
      _  ≤  (4*Cj*Aₙ*I₀)*P*ℓ^(d+2) := hcut'
      _  ≤  C*P*ℓ^k := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right hcoef hP
        · exact pow_le_pow_right₀ hℓ (by unfold k; omega)
        · positivity
        · positivity
      _ = _ := by ring
  have hincLarge : 2*n*I ≤ C*ℓ^k*P := by
    have hcb : 0 ≤ 4*Cj*Aₙ*I₀ := by positivity
    have hcc : 0 ≤ Aₙ*Cₕ^2*Cb := by positivity
    have hcoef : 2*Aₙ*I₀ ≤ C := by unfold C; linarith
    calc
      _ = 2*(n*I) := by ring
      _  ≤  2*((Aₙ*I₀)*P*ℓ^d) := mul_le_mul_of_nonneg_left hnI (by norm_num)
      _ = (2*Aₙ*I₀)*P*ℓ^d := by ring
      _  ≤  C*P*ℓ^k := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right hcoef hP
        · exact pow_le_pow_right₀ hℓ (by unfold k; omega)
        · positivity
        · positivity
      _ = _ := by ring
  have h1N : 1 ≤ N := by omega
  obtain ⟨hcutS,_,_⟩ := hSmall hN₀ h1N L hL (j*(2*pc*D)) hcut₀ hcutLarge
  obtain ⟨hincS,_,_⟩ := hSmall hN₀ h1N L hL (2*n*I) (by positivity) hincLarge
  obtain ⟨hbigS,hbigX,hbigY⟩ := hSmall hN₀ h1N L hL (t*H^2*B) (by positivity) hLarge
  have hWpos : 0<W := by unfold W; positivity
  have hWnum : Bp*W = 93312*(Bp*M)+Bp*(2*n*I)+W₀ := by unfold W; field_simp
  have hWt : W₀ ≤ Bp*W := by
    rw [hWnum]
    have hq₁ : 0≤93312*(Bp*M) := by positivity
    have hq₂ : 0≤Bp*(2*n*I) := by positivity
    linarith
  have hinc' : Bp*(2*n*I) ≤ Wmin := by
    calc
      _  ≤  (2*n*I)*Γ^2*Bp := by
        rw [mul_comm Bp]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hΓ₂) hBp.le
      _  ≤  Wmin := hincS.trans_eq (one_mul _)
  have hB₀ : 0 ≤ B := by linarith
  have hsmallt : t*H^2 ≤ t*H^2*B := le_mul_of_one_le_right (by positivity) hB₁
  change 0<W ∧ 0<B ∧ M+2*n*(m+1)*(((m:ℝ)+1)*Λ^m) ≤ W ∧
        93312*M ≤ W ∧ 2*D ≤ B ∧
        W₀ ≤ Bp*W ∧ Bp*W ≤ (93312*Cm+2)*ℓ^mM*W₀ ∧
        Γ^2*Bp*(j*(2*pc*D)) ≤ W₀ ∧
        t*H^2*Γ^2*(Bp*B) ≤ Bp*W ∧
        t*H^2*Γ*L.sq*b ≤ 1 ∧ t*H^2*Γ^2*L.I.h*b^2 ≤ 1
  refine ⟨hWpos,by linarith,?_,?_,?_,hWt,?_,?_,?_,?_,?_⟩
  · unfold W I
    nlinarith [div_nonneg hW₀₀.le hBp.le]
  · unfold W
    linarith [mul_nonneg (mul_nonneg (show 0 ≤ (2:ℝ) by norm_num) hn) hI,
      div_nonneg hW₀₀.le hBp.le]
  · unfold B
    linarith
  · rw [hWnum]
    have hW' : W₀ ≤ ℓ^mM*W₀ := le_mul_of_one_le_left hW₀₀.le (one_le_pow₀ hℓ)
    calc
      _  ≤  93312*(Cm*ℓ^mM*W₀)+Wmin+W₀ :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hM' (by norm_num)) hinc') le_rfl
      _  ≤  93312*(Cm*ℓ^mM*W₀)+ℓ^mM*W₀+ℓ^mM*W₀ :=
        add_le_add (add_le_add le_rfl (hW₀.trans hW')) hW'
      _ = _ := by ring
  · calc
      _ = (j*(2*pc*D))*Γ^2*Bp := by ring
      _  ≤  _ := hcutS.trans ((one_mul _).le.trans hW₀)
  · calc
      _ = (t*H^2*B)*Γ^2*Bp := by ring
      _  ≤  _ := hbigS.trans ((one_mul _).le.trans (hW₀.trans hWt))
  · calc
      _  ≤  (t*H^2*B)*Γ*L.sq*b := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmallt hΓ₀)
            (Real.sqrt_nonneg _)) (by positivity)
      _  ≤  _ := hbigX
  · calc
      _  ≤  (t*H^2*B)*Γ^2*L.I.h*b^2 := by
        have hh : 0 ≤ L.I.h := by rw [hL.1]; unfold sch1 powScale; positivity
        gcongr
      _  ≤  _ := hbigY

end ChaosF.S7
