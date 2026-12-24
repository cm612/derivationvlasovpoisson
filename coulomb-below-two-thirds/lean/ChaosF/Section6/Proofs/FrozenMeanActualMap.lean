module
public import ChaosF.Section6.Proofs.FrozenMeanConcreteIntegrals
public import ChaosF.Section6.Proofs.FrozenMeanConcreteField
public import ChaosF.Section6.Proofs.FrozenMeanBaseDerivative
public import ChaosF.Section6.Proofs.FrozenMeanModelBounds
public import ChaosF.Section6.Proofs.FrozenMeanRawSplit

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory ChaosF.Proofs
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

noncomputable def frozenJetConst (Bs : ℕ → ℝ) (j : ℕ) : ℝ := max 0 (Bs j)*2^j*10^3
noncomputable def frozenErrorConst (Bs : ℕ → ℝ) (H : ℝ) : ℝ :=
  18*H + (9*H)*(max 0 (Bs 2)*10^4*2+max 0 (Bs 1)*10^3)

/-- The row budget implies the normalized density certificate for the
actual frozen left position, uniformly in the fixed right offset. -/
theorem frozen_actual_map_bounds {F : Pred} {N n : ℕ} (s t : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (ht : t∈Icc s F.θ) (hr : 0<scRf N) (hτ : 0 ≤ scTau N) (hτ1 : scTau N ≤ 1)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (H J : ℝ) (hH : 0 ≤ H) (hJ : 2 ≤ J)
    (hJ' : ∀ k : ℕ, 2 ≤ k → k ≤ 9 → frozenJetConst Bs k ≤ J)
    (hX : ∀ u∈Icc s F.θ, ContDiff ℝ 2 (frozenLeftPath F (N:=N) s (Zh (M e).1) u) ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 (frozenLeftPath F (N:=N) s (Zh (M e).1) u) x‖ ≤ H*scRf N^2)
    (hE : ∀ u∈Icc s F.θ,
      ContDiff ℝ 2 (fun x => E F.E.f u (frozenLeftPath F (N:=N) s (Zh (M e).1) u x)) ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 (fun x => E F.E.f u (frozenLeftPath F (N:=N) s (Zh (M e).1) u x)) x‖ ≤ H*scRf N^2)
    (hη : frozenErrorConst Bs H*scRf N ≤ 1/16)
    (hrow : let i := (M e).1; let j := (M e).2
      let B := ∑ k∈(Finset.univ.erase i).erase j,F.Bw s Zh (Icc F.α F.θ) i k
      B ≤ 1 ∧ 2*scTau N+(frozenJetConst Bs 1*B+2*Cf*scTau N^2) ≤ 1/16) :
    let U := ball (0:Pos) 3
    let i := (M e).1
    let j := (M e).2
    let Z (x : Pos) := (F.path s (frozenRawArray Zh M ξ Q ω e x) i t+
      F.corr s (frozenRawArray Zh M ξ Q ω e x) i j t).1
    let φ := frozenNormalize (scRf N) Z
    let η := frozenErrorConst Bs H*scRf N
    ∃ W : Pos → Pos,
      let ψ := frozenNormalize (scRf N) W
      (∀ x∈U, DifferentiableAt ℝ φ x) ∧ ContDiffOn ℝ ∞ₛ ψ U ∧
      (∀ x∈U, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) ∧
      (∀ x∈U, ‖fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) ∧
      (∀ x∈U, dist (φ x) (ψ x) ≤ η) ∧
      (∀ x∈U, ‖fderiv ℝ φ x-fderiv ℝ ψ x‖ ≤ η) ∧
      (∀ x∈U, ∀ j, 1 ≤ j → j ≤ 9 → ‖iteratedFDeriv ℝ j ψ x‖ ≤ J) := by
  let U := ball (0:Pos) 3
  let i := (M e).1
  let j := (M e).2
  let r := scRf N
  let η := frozenErrorConst Bs H*r
  let ξ₀ := freeze M Q e (glue M ξ (Function.update ω e (0,0)))
  let Z₀ := shift Zh ξ₀
  let S := (Finset.univ.erase i).erase j
  let B := ∑ k∈S, F.Bw s Zh (Icc F.α F.θ) i k
  let X := frozenLeftPath F (N:=N) s (Zh i)
  let E₁ := fun u x => E F.E.f u (X u x)
  let Ya := fun x => charge N • ∑ k∈S, ∫ u in Ioc s t, (t-u) • F.KR (X u x-(F.path s Z₀ k u).1)
  let Yb := fun x => charge N • ∑ k∈S, ∫ u in Ioc s t, (t-u) • F.KR (frozenTangent X u x-(F.path s Z₀ k u).1)
  let Ea := fun x => ∫ u in Ioc s t, (t-u) • E₁ u x
  let Eb := fun x => ∫ u in Ioc s t, (t-u) • frozenTangent E₁ u x
  let C := (9*H)*(max 0 (Bs 2)*10^4*2+max 0 (Bs 1)*10^3)
  have hC : 0 ≤ C := by unfold C; positivity
  have hr' : 0<r := hr
  have hτJ : (∫ u in Ioc s t, (t-u)) ≤ scTau N^2 := by
    rw [←intervalIntegral.integral_of_le ht.1]
    have ht' : t-s ≤ scTau N := by linarith [h.ok.length,h.mem.1,ht.2]
    have he : (∫ u in s..t, (t-u)) = (t-s)^2/2 := by
      change (∫ u in s..t, (fun _ : ℝ => t) u-id u) = _
      rw [intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable s t),
        intervalIntegral.integral_const]
      change (t-s) • t - (∫ u in s..t, u) = _
      rw [integral_id]
      simp only [smul_eq_mul]
      ring
    rw [he]
    have h2 := pow_le_pow_left₀ (sub_nonneg.mpr ht.1) ht' 2
    nlinarith [sq_nonneg (t-s)]
  have hτB : scTau N^2 ≤ 1 := pow_le_one₀ hτ hτ1
  have hZξ : ∀ k, ‖ξ₀ k‖ ≤ 1 := frozen_array_unit M ξ Q ω e (0,0)
  have hYb := frozen_concrete_force_integrals s t Zh ξ₀ hZξ i j P Bs T pad Cf cf h ht hr hexp H hH hX
  obtain ⟨a,L,heB,hLB,hEa⟩ := frozen_concrete_field_integrals s t (Zh i) P Bs T pad Cf cf h ht hr hexp H hH hE
  have heB' : Eb = (fun x => a+L x) := heB
  have hcf := h.env.data.C_pos.le
  let Z := fun x => X t x+Ya x-Ea x
  let W := fun x => frozenTangent X t x+Yb x-Eb x
  have hZeq : (fun x => (F.path s (frozenRawArray Zh M ξ Q ω e x) i t+
      F.corr s (frozenRawArray Zh M ξ Q ω e x) i j t).1)=Z :=
    funext fun x => frozen_actual_split s t Zh M ξ Q ω e x P Bs T pad Cf cf h ht
  have hWform : W = fun x => (X t 0-a)+(fderiv ℝ (X t) 0-L) x+Yb x := by
    funext x
    unfold W frozenTangent
    rw [heB']
    change X t 0+fderiv ℝ (X t) 0 x+Yb x-(a+L x) = (X t 0-a)+(fderiv ℝ (X t) 0 x-L x)+Yb x
    simp only [sub_eq_add_neg,neg_add]
    abel
  have hsame : Z 0=W 0 := by
    simp only [Z,W,Ya,Yb,Ea,Eb,frozenTangent,map_zero,add_zero]
  have hXd (x : Pos) : DifferentiableAt ℝ (X t) x :=
    (hX t ht).1.differentiable (by norm_num) x
  have hBase := frozen_base_derivative_close s P Bs T pad Cf cf h hexp hr hτ (Zh i) t ht 0 (hXd 0)
  have hL₀ : ‖fderiv ℝ (X t) 0-L+r • ContinuousLinearMap.id ℝ Pos‖ ≤ r*(2*scTau N+2*Cf*scTau N^2) := by
    have he : fderiv ℝ (X t) 0-L+r • ContinuousLinearMap.id ℝ Pos =
      (fderiv ℝ (X t) 0+r • ContinuousLinearMap.id ℝ Pos)-L := by abel
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add hBase
      (hLB.trans (mul_le_mul_of_nonneg_left hτJ (by positivity : 0 ≤ 2*Cf*r)))).trans_eq (by ring))
  have hYbj (x : Pos) (hx : x∈U) (k : ℕ) (hk : 1 ≤ k) :
      ‖iteratedFDeriv ℝ k Yb x‖ ≤ frozenJetConst Bs k*r*B := hYb.2.1 x hx k hk
  have hYd (x : Pos) (hx : x∈U) : ‖fderiv ℝ Yb x‖ ≤ r*(frozenJetConst Bs 1*B) := by
    rw [←norm_iteratedFDeriv_one]
    exact (hYbj x hx 1 le_rfl).trans_eq (by ring)
  have hEr (x : Pos) (hx : x∈U) : ‖Ea x-Eb x‖ ≤ 9*H*r^2 := by
    exact (hEa x hx).2.1.trans ((mul_le_mul_of_nonneg_left (hτJ.trans hτB) (by positivity)).trans_eq (by ring))
  have hErd (x : Pos) (hx : x∈U) : ‖fderiv ℝ Ea x-fderiv ℝ Eb x‖ ≤ 9*H*r^2 := by
    exact (hEa x hx).2.2.trans ((mul_le_mul_of_nonneg_left (hτJ.trans hτB) (by positivity)).trans_eq (by ring))
  have hv (x : Pos) (hx : x∈U) : ‖Z x-W x‖ ≤ r*η := by
    have hh := (frozen_tangent_errors X t r H hH (hX t ht).1.contDiffOn (fun y _ => (hX t ht).2 y) x hx).1
    have he : Z x-W x=(X t x-frozenTangent X t x)+(Ya x-Yb x)-(Ea x-Eb x) := by unfold Z W; abel
    rw [he]
    refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))).trans ?_
    have hYr : ‖Ya x-Yb x‖ ≤ C*r^2 := (hYb.2.2 x hx).2.1.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrow.1 (by positivity : 0≤C*r^2))
    exact (add_le_add (add_le_add hh hYr) (hEr x hx)).trans_eq (by unfold η frozenErrorConst C; ring)
  -- The derivative comparison is the same sum, with the affine
  -- reference error gaining the full squared offset radius.
  have hEbd (x : Pos) : HasFDerivAt Eb L x := by
    rw [heB']
    exact L.hasFDerivAt.const_add _
  have hd (x : Pos) (hx : x∈U) :
      ‖fderiv ℝ (X t) x+fderiv ℝ Ya x-fderiv ℝ Ea x-
        ((fderiv ℝ (X t) 0-L)+fderiv ℝ Yb x)‖ ≤ r*η := by
    have hh := (frozen_tangent_errors X t r H hH (hX t ht).1.contDiffOn (fun y _ => (hX t ht).2 y) x hx).2
    rw [frozen_tangent_fderiv] at hh
    have he : fderiv ℝ (X t) x+fderiv ℝ Ya x-fderiv ℝ Ea x-
        ((fderiv ℝ (X t) 0-L)+fderiv ℝ Yb x) =
        (fderiv ℝ (X t) x-fderiv ℝ (X t) 0)+(fderiv ℝ Ya x-fderiv ℝ Yb x)-
          (fderiv ℝ Ea x-fderiv ℝ Eb x) := by rw [(hEbd x).fderiv]; abel
    rw [he]
    refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))).trans ?_
    have hYr : ‖fderiv ℝ Ya x-fderiv ℝ Yb x‖ ≤ C*r^2 := (hYb.2.2 x hx).2.2.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrow.1 (by positivity : 0≤C*r^2))
    have hh' : ‖fderiv ℝ (X t) x-fderiv ℝ (X t) 0‖ ≤ 9*H*r^2 := hh.trans (by nlinarith [mul_nonneg hH (sq_nonneg r)])
    exact (add_le_add (add_le_add hh' hYr) (hErd x hx)).trans_eq (by unfold η frozenErrorConst C; ring)
  have hsmall : (2*scTau N+2*Cf*scTau N^2)+frozenJetConst Bs 1*B ≤ 1/16 := by
    have hh := hrow.2
    change 2*scTau N+(frozenJetConst Bs 1*B+2*Cf*scTau N^2) ≤ _ at hh
    linarith
  have hYhigh (x : Pos) (hx : x∈U) (k : ℕ) (hk : 2 ≤ k) (hk9 : k ≤ 9) :
      ‖iteratedFDeriv ℝ k Yb x‖ ≤ r*J := by
    refine (hYbj x hx k (by omega)).trans ?_
    have hJ0 : 0 ≤ frozenJetConst Bs k := by unfold frozenJetConst; positivity
    exact (mul_le_mul_of_nonneg_left hrow.1 (mul_nonneg hJ0 hr'.le)).trans
      (by rw [mul_one,mul_comm]; exact mul_le_mul_of_nonneg_left (hJ' k hk hk9) hr'.le)
  have hmap := frozen_model_bounds r J η (2*scTau N+2*Cf*scTau N^2) (frozenJetConst Bs 1*B)
    hr hη hsmall (X t) Ya Ea Yb (X t 0-a) (fderiv ℝ (X t) 0-L)
    (fun x _ => hXd x) (fun x hx => (hYb.2.2 x hx).1)
    (fun x hx => (hEa x hx).1) hYb.1 (by
      rw [show X t 0+Ya 0-Ea 0 = Z 0 from rfl,hsame,hWform]
      simp)
    hL₀ hYd hJ hYhigh (fun x hx => by have hh := hv x hx; rw [hWform] at hh; exact hh) hd
  dsimp only
  rw [hZeq]
  refine ⟨W,?_⟩
  rw [hWform]
  exact hmap

end ChaosF.S6
