module
public import ChaosF.Section6.Proofs.FrozenMeanActualMap
public import ChaosF.Section6.Proofs.FrozenMeanAbsoluteDensity
public import ChaosF.Section6.Proofs.FrozenProbe

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory ChaosF.Proofs
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- Conditional on the fixed right offset, integrate the signed fine
force under the left bump and retain a uniform absolute-force bound.
The original clipped integrand is used, not its extension off support. -/
theorem frozen_conditional_force (J : ℝ) (hJ : 2 ≤ J) :
    ∃ K : ℝ, 0<K ∧ ∀ {F : Pred} {N n : ℕ} {Bs : ℕ → ℝ}
      (s t : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N)
      (hM : IsMatching M) (ξ : Fin N → Pos) (Q : Finset (Fin n))
      (ω : Fin n → Pos × Pos) (e : Fin n) (y : Pos) (b : Pos → ℝ) (η : ℝ),
      0 ≤ η → Cutoff F.E.ζ → 0<F.E.ε N → F.E.ε N ≤ scRho N →
      IsSmoothed Bs (F.E.K N) (scRho N) F.Kt → 0<scRf N →
      ContDiffOn ℝ ∞ₛ b (ball (0:Pos) 3) → (∀ x, 0 ≤ b x) →
      (∀ x, 1<‖x‖ → b x=0) →
      (∀ x∈ball (0:Pos) 3, ∀ j ≤ 8, ‖iteratedFDeriv ℝ j b x‖ ≤ J) →
      (∀ x, ‖x‖ ≤ 1 → F.den s (frozenArray Zh M ξ Q ω e (x,0)) (M e).1 (M e).2=1) →
      let U := ball (0:Pos) 3
      let i := (M e).1
      let j := (M e).2
      let Z (x : Pos) := (F.path s (frozenRawArray Zh M ξ Q ω e x) i t+
        F.corr s (frozenRawArray Zh M ξ Q ω e x) i j t).1
      let φ := frozenNormalize (scRf N) Z
      (∃ W : Pos → Pos,
        let ψ := frozenNormalize (scRf N) W
        (∀ x∈U, DifferentiableAt ℝ φ x) ∧ ContDiffOn ℝ ∞ₛ ψ U ∧
        (∀ x∈U, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) ∧
        (∀ x∈U, ‖fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) ∧
        (∀ x∈U, dist (φ x) (ψ x) ≤ η) ∧
        (∀ x∈U, ‖fderiv ℝ φ x-fderiv ℝ ψ x‖ ≤ η) ∧
        (∀ x∈U, ∀ j, 1 ≤ j → j ≤ 9 → ‖iteratedFDeriv ℝ j ψ x‖ ≤ J)) →
      let D (x : Pos) := fineK F.E F.Kt N (F.dz s (frozenArray Zh M ξ Q ω e (x,y)) i j t).1
      let L := (4*Real.pi*(2+max 0 (Bs 0)))*scRho N*K*scRf N^(-(3:ℝ))
      ‖∫ x, b x • D x‖ ≤ L*((scRho N/scRf N)^8+η) ∧
      (∫ x, b x*‖D x‖) ≤ L := by
  obtain ⟨K₁,hK₁,hcancel⟩ := frozen_actual_spatial_cancel J (by linarith)
  obtain ⟨K₂,hK₂,habs⟩ := frozen_mean_absolute_density
  let K := 1+K₁+K₂*J
  have hK : 0<K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro F N n Bs s t Zh M hM ξ Q ω e y b η hη hcut he heρ hsm hr hb hbn hb₀ hbj hden U i j Z φ hmap
  let z := (F.pred s (frozenArray Zh M ξ Q ω e (0,y)) j i t).1
  let D (x : Pos) := fineK F.E F.Kt N (F.dz s (frozenArray Zh M ξ Q ω e (x,y)) i j t).1
  let G := fineK F.E F.Kt N
  let m := 4*Real.pi*(2+max 0 (Bs 0))
  let L := m*scRho N*K*scRf N^(-(3:ℝ))
  have hij : i≠j := fun hh => by
    have haux : (Sum.inl e : Fin n ⊕ Fin n) = Sum.inr e := hM (show (M e).1=(M e).2 from hh)
    cases haux
  have hpos (x : Pos) (hx : ‖x‖ ≤ 1) : D x=G (Z x-z) := by
    have hSep := frozen_relative_separates (F:=F) s Zh M ξ Q ω e hij x y t
    change (F.dz s (frozenArray Zh M ξ Q ω e (x,y)) i j t).1 =
      (F.pred s (frozenArray Zh M ξ Q ω e (x,0)) i j t).1-z at hSep
    have hRaw := frozen_raw_pred_eq s Zh M hM ξ Q ω e x hx t (hden x hx)
    rw [frozen_raw_array_eq Zh M hM ξ Q ω e x hx] at hRaw
    change (F.pred s (frozenArray Zh M ξ Q ω e (x,0)) i j t)=_ at hRaw
    change G (F.dz s (frozenArray Zh M ξ Q ω e (x,y)) i j t).1=_
    rw [hSep,hRaw]
    exact congrArg (fun p : Phase => G (p.1-z)) (by
      rw [frozen_raw_array_eq Zh M hM ξ Q ω e x hx])
  have hVec : (∫ x, b x • D x) = ∫ x, b x • G (Z x-z) := by
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change b x • D x = b x • G (Z x-z)
    by_cases hx : ‖x‖ ≤ 1
    · rw [hpos x hx]
    · rw [hb₀ x (lt_of_not_ge hx),zero_smul,zero_smul]
  have hAbs : (∫ x, b x*‖D x‖) = ∫ x, b x*‖G (Z x-z)‖ := by
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change b x*‖D x‖ = b x*‖G (Z x-z)‖
    by_cases hx : ‖x‖ ≤ 1
    · rw [hpos x hx]
    · rw [hb₀ x (lt_of_not_ge hx),zero_mul,zero_mul]
  obtain ⟨W,hφd,hψ,hφn,hψn,hclose,hclose',hψj⟩ := hmap
  have hρ := he.trans_le heρ
  have hm : 0 ≤ m := by unfold m; positivity
  have hKn : K₁ ≤ K := by unfold K; nlinarith
  have hKa : K₂*J ≤ K := by unfold K; linarith
  change ‖∫ x, b x • D x‖ ≤ L*((scRho N/scRf N)^8+η) ∧ (∫ x, b x*‖D x‖) ≤ L
  constructor
  · rw [hVec]
    exact (hcancel hcut he heρ hsm hr Z W b η z hη hφd hψ hb hb₀ hφn hψn hclose hclose' hψj hbj).trans
      (by unfold L m; gcongr)
  · rw [hAbs]
    obtain ⟨hi,_,hmass,_⟩ := frozen_fine_mean_kernel hcut he heρ hsm
    have hg (x : Pos) : Z x-z=(Z 0-z)-scRf N • φ x := by
      rw [show Z x=Z 0+(-scRf N) • φ x from frozen_normalize_unnormalize (scRf N) hr.ne' Z x,neg_smul]
      abel
    have hga : (∫ x, b x*‖G (Z x-z)‖) = ∫ x, b x*‖G ((Z 0-z)-scRf N • φ x)‖ := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change b x*‖G (Z x-z)‖ = b x*‖G ((Z 0-z)-scRf N • φ x)‖
      rw [hg x]
    rw [hga]
    have hb' (x : Pos) (hx : x∈U) : b x ≤ J := by
      have hh := hbj x hx 0 (by norm_num)
      simpa [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (hbn x)] using hh
    have hAbsB := habs φ b J (by linarith) (frozen_normalize_zero _ Z) hφd hφn hbn hb' hb₀
      (Z 0-z) (scRf N) hr (fun x => ‖G x‖) (fun _ => norm_nonneg _) hi.norm
    refine hAbsB.trans ?_
    calc
      _ ≤ K₂*J*scRf N^(-(3:ℝ))*(m*scRho N) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = (m*scRho N)*(K₂*J)*scRf N^(-(3:ℝ)) := by ring
      _ ≤ _ := by unfold L; gcongr

end ChaosF.S6
