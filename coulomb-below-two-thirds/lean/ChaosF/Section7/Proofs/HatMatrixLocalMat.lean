module
public import ChaosF.Section7.Proofs.HatMatrixGridSelect
public import ChaosF.Section7.Proofs.HatMatrixDeterministic
public import ChaosF.Section7.Proofs.HatMatrixBoundaryFine
public import ChaosF.Section7.Proofs.MatrixConstants

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false
/-- The three exact PropSums fields needed for the deterministic
coincidence cases. W1 supplies these; the exterior clause is irrelevant
to the matrix estimate. -/
structure HatMatrixPrior {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (Y : Fin N→Fin N→ℝ→Pos) (κ A : ℝ) (S₀ S : Finset (Fin N)) : Prop where
  near : ∀ z∈Icc (F.E.ε N) (scRho N), ∑ i∈S,∑ j∈S.erase i,
    Ww F L false Z Y κ z (Icc L.I.b L.T') i j*∑ k∈(S.erase i).erase j,Tw F L false Z (Icc F.α F.θ) i k*
      ∑ l∈((S₀.erase i).erase j).erase k,(bn F L false Z S₀ i l+bn F L false Z S₀ k l)≤A*(N*scTau N^3*L.sq)
  partner : ∀ z∈Icc (F.E.ε N) (scRho N),
    ∑ i∈S,∑ j∈(S.erase i).filter (fun j=>scRdir N≤L.I.pr F.E false (Z i) (Z j)),
      Ww F L false Z Y κ z (Icc L.I.b L.T') i j*bn F L false Z S₀ i j*
        ∑ k∈(S.erase i).erase j,Tw F L false Z (Icc F.α F.θ) i k≤A*scTau N^2
  repeated : ∀ z∈Icc (F.E.ε N) (scRho N), ∑ i∈S,∑ j∈S.erase i,
    Ww F L false Z Y κ z (Icc L.I.b L.T') i j*∑ k∈(S.erase i).erase j,Tw F L false Z (Icc F.α F.θ) i k*
      (bn F L false Z S₀ i k+bn F L false Z S₀ j k)≤A*(N*scTau N*(charge N*scTau N+charge N*scTau N*L.I.h/scRf N))

set_option maxHeartbeats 800000 in
theorem hat_matrix_prior_mono {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (Y : Fin N→Fin N→ℝ→Pos) (κ A B : ℝ) (S₀ S : Finset (Fin N)) (hAB : A≤B) (hh : 0≤L.I.h)
    (h : HatMatrixPrior F L Z Y κ A S₀ S) : HatMatrixPrior F L Z Y κ B S₀ S :=
  ⟨fun z hz=>(h.near z hz).trans (mul_le_mul_of_nonneg_right hAB (by unfold Restart.sq scTau powScale; positivity)),
    fun z hz=>(h.partner z hz).trans (mul_le_mul_of_nonneg_right hAB (sq_nonneg _)),
    fun z hz=>(h.repeated z hz).trans (mul_le_mul_of_nonneg_right hAB (by unfold charge scTau scRf powScale; positivity))⟩

set_option maxHeartbeats 800000 in
theorem hat_matrix_prepare_bounds {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (Y : Fin N→Fin N→ℝ→Pos) (κ z χK ProbeK SmallK A : ℝ)
    (S₀ S : Finset (Fin N)) (hN : 2≤N) (hh : 0<L.I.h)
    (hW : ∀ i j,0≤Ww F L false Z Y κ z (Icc L.I.b L.T') i j)
    (hT : ∀ i j,0≤Tw F L false Z (Icc F.α F.θ) i j)
    (hD : ∀ i j,0≤bn F L false Z S₀ i j)
    (hχK : χK≤A) (hProbeK : ProbeK≤A) (hSmallK : SmallK≤A)
    (hz : z∈Icc (F.E.ε N) (scRho N))
    (hProbe : HatMatrixProbeBounds F L false Z Y κ z ProbeK S₀ S)
    (hOld : HatMatrixPrior F L Z Y κ χK S₀ S)
    (hSmall : ∑ i∈S,∑ j∈S.erase i,(if L.I.pr F.E false (Z i) (Z j)≤scRdir N then
      Ww F L false Z Y κ z (Icc L.I.b L.T') i j*bn F L false Z S₀ i j*
      ∑ k∈(S.erase i).erase j,Tw F L false Z (Icc F.α F.θ) i k else 0)≤
        SmallK*(N*scRdir N*(charge N/(F.E.ε N*scBf N)))) :
    HatMatrixBounds F L false Z Y κ z A S₀ S := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hn _
  have hb : 0<scBf N := Real.rpow_pos_of_pos hn _
  have hq : 0≤charge N := by unfold charge; positivity
  have hRdir : 0<scRdir N := by unfold scRdir scRf powScale; positivity
  let W := fun i j=>Ww F L false Z Y κ z (Icc L.I.b L.T') i j
  let T := Tw F L false Z (Icc F.α F.θ)
  let D := bn F L false Z S₀
  have hProbe' := hat_matrix_probe_bounds_mono F L false Z Y κ z ProbeK A hProbeK hN hh S₀ S hProbe
  have hOld' := hat_matrix_prior_mono F L Z Y κ χK A S₀ S hχK hh.le hOld
  refine ⟨hProbe'.triple,hProbe'.four,hProbe'.five,?_,?_,?_⟩
  · rw [matrix_triple_sum_nested]
    exact hOld'.near z hz
  · rw [matrix_triple_sum_nested]
    exact hOld'.repeated z hz
  · have H := matrix_direct_split S W T D (fun i j=>L.I.pr F.E false (Z i) (Z j)) (scRdir N) hW hT hD
    have H1 := hOld'.partner z hz
    have H2 := hSmall.trans (mul_le_mul_of_nonneg_right hSmallK (by positivity))
    exact H.trans ((add_le_add H1 H2).trans_eq (by ring))

set_option maxHeartbeats 800000 in
/-- Exact frozen mat field, given the common normalized inputs. -/
theorem hat_matrix_local_final {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (Y : Fin N→Fin N→ℝ→Pos) (κ Λ Λ₀ Λ₁ A : ℝ)
    (S₀ S : Finset (Fin N)) (hS : S⊆S₀) (hN : 2≤N) (hβ : BetaRange F.E.β)
    {ΛL : ℝ} (hL : L.Ok F ΛL) (hΛ₀ : 0≤Λ₀) (hA : 0≤A) (hp : L.I.Prices F.E false Λ₀ S₀ Z)
    (hB : ∀ i j,0≤L.I.Bker F.E false L.I.d (Z i) (Z j) ∧ L.I.Bker F.E false L.I.d (Z i) (Z j)≤charge N/L.I.d^3)
    (hcap : ∀ i,∑ j∈S₀.erase i,min 1 (L.I.Bker F.E false L.I.d (Z i) (Z j))≤Λ₀)
    (hT : ∀ i j,0≤Tw F L false Z (Icc F.α F.θ) i j)
    (hcoef : 100*(1+Λ)*(1+Λ₀)*A≤Λ₁)
    (hcoef' : 100*(1+Λ)*(1+Λ₀)*A≤(N:ℝ)^(1/10000:ℝ))
    (hdata : ∀ z∈Icc (F.E.ε N) (scRho N),HatMatrixBounds F L false Z Y κ z A S₀ S) :
    ∀ z∈Icc (F.E.ε N) (scRho N),∀ sl : Fin N→ℝ,DevBound F L false Z Λ S₀ sl→
      ∑ i∈S,∑ j∈S.erase i,Ww F L false Z Y κ z (Icc L.I.b L.T') i j*
        ∑ k∈(S.erase i).erase j,Tw F L false Z (Icc F.α F.θ) i k*(matT F L false Z L.I.d S₀ sl i+matT F L false Z L.I.d S₀ sl k)≤
      Λ₁*(N*scTau N^3*(L.I.h^3*(charge N/L.I.d^3)*(L.I.h+a0 L.I.d N)))+tiny L (1/10000)/scTau N := by
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hN L hL.level
  have hh := ht.trans_le hth
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hM := (matrix_cap_bounds hN L hL.level).1
  have ha0 : 0≤a0 L.I.d N := by unfold a0 scD likelihoodScale charge; positivity
  intro z hz sl hsl
  have hΛ : 0≤Λ := nonneg_of_mul_nonneg_left ((Finset.sum_nonneg (fun i _=>sq_nonneg (sl i))).trans hsl.square) hh
  have H := hat_matrix_deterministic F L false Z Y κ z Λ Λ₀ A hΛ hΛ₀ hA S₀ S hS hp hN hβ hL hB hcap hT
    (hdata z hz) sl hsl
  rw [matrix_triple_sum_nested] at H
  let lead := N*scTau N^3*(L.I.h^3*(charge N/L.I.d^3)*(L.I.h+a0 L.I.d N))
  let small := tiny L (1/5000)/scTau N
  let C := 100*(1+Λ)*(1+Λ₀)*A
  have hlead : 0≤lead := by unfold lead; positivity [show 0≤charge N/L.I.d^3 from zero_le_one.trans hM]
  refine H.trans ?_
  change C*(lead+small)≤Λ₁*lead+tiny L (1/10000)/scTau N
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hcoef hlead) (matrix_absorb_tiny hN L hh.le C hcoef')

end ChaosF.Proofs
