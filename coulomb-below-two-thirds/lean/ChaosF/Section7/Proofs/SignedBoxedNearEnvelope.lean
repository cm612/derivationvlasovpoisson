module
public import ChaosF.Section7.Proofs.SignedBoxedReplacementClass
public import ChaosF.Section7.Proofs.SignedNearReplacementEnvelope

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 Classical ChaosF.Proofs

/-- Assemble the actual conditional replacement envelope over all
dyadic classes in the source box. The geometric assumption concerns
only weighted receiver counts, with no restriction on source labels. -/
theorem signed_boxed_near_envelope {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (ha : L.I.a∈paddedWindow F.E.T pad)
    (hW : Icc L.I.a (L.I.a+L.I.h) ⊆ paddedWindow F.E.T pad)
    (hsmall : Cf*L.I.h^2 ≤ 1/24)
    (hε : 0 < F.E.ε N) (hh : 0 < L.I.h) (hd : 0 < rr L)
    (y : ℝ) (hy : 2*rr L ≤ y) (K : ℕ) (hK : y/rr L ≤ (2:ℝ)^K)
    (R : ℝ) (V : ℕ → ℕ) (hv : ∀ k∈Finset.range (K+1),
      2*(R+Cf*L.I.h) ≤ (2:ℝ)^(V k)*(y/(2:ℝ)^k/L.I.h))
    (μ : Measure Phase) [IsProbabilityMeasure μ] (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hμ : μ ≤ ENNReal.ofReal ρ • RepulsiveChaos.markLaw F.E.f L.I.a)
    (X : Set Phase) (hX : MeasurableSet X) (hXr : ∀ z∈X, ‖z.2‖ ≤ R)
    {ι : Type*} [Fintype ι] (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (x : ι → Phase) (hx : ∀ i, ‖(x i).2‖ ≤ R)
    (W B cap : ℝ) (hW0 : 0 ≤ W) (hB : 0 ≤ B) (hc : 0 ≤ cap) (hWt : ∑ i, π i ≤ W) :
    let r := fun k : ℕ => y/(2:ℝ)^k
    let U := fun k => (Finset.range (V k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
    let I := (Finset.range (K+1)).sigma U
    let l := (216*729)*ρ*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*L.I.h
    let q := charge N
    (∀ k∈Finset.range (K+1), ∀ u∈U k, ∀ z∈X,
      ∑ i∈Finset.univ.filter (fun i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
        ‖(F.E.φ t L.I.a (x i)).1-(F.E.φ t L.I.a z).1‖ ≤ 3*r k ∧
        ‖(F.E.φ t L.I.a (x i)).2-(F.E.φ t L.I.a z).2‖ ≤ 3*u), π i ≤
      W*(l*(r k)^2*u*min 1 (u^3))+B) →
    let A := fun p => outForce χ F.E.ζ (F.E.ε N) (rr L) p-outForce χ F.E.ζ (F.E.ε N) y p
    ∃ D : Phase → ℝ, Measurable D ∧
      (∀ z, 0 ≤ D z ∧ D z ≤ (I.card:ℝ)*(1600*W*q*l*y+B*cap)) ∧
      (∀ z∈X, (∑ i, π i*min cap ‖signedKernelImpulse F L A (x i) z‖) ≤ D z) ∧
      (N:ℝ)*(∫ z, D z^2 ∂μ) ≤ (I.card:ℝ)^2*(1600^2*q*l*W*(W*l*y^2+B)) := by
  classical
  let r := fun k : ℕ => y/(2:ℝ)^k
  let U := fun k => (Finset.range (V k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
  let I := (Finset.range (K+1)).sigma U
  let l := (216*729)*ρ*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*L.I.h
  let q := charge N
  let C₀ := 1600*W*q*l*y+B*cap
  let C₁ := 1600^2*q*l*W*(W*l*y^2+B)
  let hit := fun (j : Σ _ : ℕ, ℝ) z i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
    ‖(F.E.φ t L.I.a (x i)).1-(F.E.φ t L.I.a z).1‖ ≤ r j.1 ∧
    ‖(F.E.φ t L.I.a (x i)).2-(F.E.φ t L.I.a z).2‖ ≤ j.2
  have hy0 : 0 < y := by linarith
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hNpos : (0:ℝ)<N := by exact_mod_cast (show 0<N from (by decide : 0<2).trans_le h.two)
  have hNq : (N:ℝ)*q=1 := by unfold q charge; exact mul_inv_cancel₀ hNpos.ne'
  have hl : 0 ≤ l := by
    unfold l
    have := coarseMassK_nonneg Cf cf h.env.data.C_pos.le
    have := h.env.data.C_pos
    positivity
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  dsimp only
  intro hgeom
  have hClass (j : Σ _ : ℕ, ℝ) (hj : j∈I) :
      ∃ D : Phase → ℝ, Measurable D ∧ (∀ z, 0 ≤ D z ∧ D z ≤ C₀) ∧
        (∀ z∈X, min cap (1600*q/(r j.1*j.2))*(∑ i∈Finset.univ.filter (hit j z), π i) ≤ D z) ∧
        (N:ℝ)*(∫ z, D z^2 ∂μ) ≤ C₁ := by
    obtain ⟨hk,hu⟩ := Finset.mem_sigma.mp hj
    have hr0 : 0 < r j.1 := by unfold r; positivity
    have hru : r j.1 ≤ y := div_le_self hy0.le (one_le_pow₀ (by norm_num))
    have hu0 : 0 < j.2 := by obtain ⟨k,_,he⟩ := Finset.mem_image.mp hu; rw [←he]; positivity
    have hru' : r j.1 ≤ L.I.h*j.2 := by
      obtain ⟨k,_,he⟩ := Finset.mem_image.mp hu
      rw [←he,show L.I.h*(2^k*(r j.1/L.I.h))=2^k*r j.1 by field_simp [hh.ne']]
      exact le_mul_of_one_le_left hr0.le (one_le_pow₀ (by norm_num))
    have he : L.I.a+L.I.h-L.I.a=L.I.h := by ring
    have hg := hgeom j.1 hk j.2 hu
    have hsmall' : Cf*(L.I.a+L.I.h-L.I.a)^2 ≤ 1/4 := by rw [he]; exact hsmall.trans (by norm_num)
    have hyu : r j.1 ≤ (L.I.a+L.I.h-L.I.a)*j.2 := by rwa [he]
    obtain ⟨d,hDm,hD0,hDhit,hDcap,hVar⟩ :=
      signed_boxed_replacement_class h.env.data h.env.flow ha hW (by linarith)
        hsmall' hr0 hu0 hyu μ ρ hρ hμ X hX x π hπ N q W B (cap/1600)
        hNpos.le hq hNq hWt hW0 hB (by positivity) (by simpa only [he,l,r,U] using hg)
    have hDcap' (z) : d z ≤ W*q*l*r j.1*min 1 (j.2^3)+B*min (cap/1600) (q/(r j.1*j.2)) := by
      simpa only [he,l] using hDcap z
    have hVar' : (N:ℝ)*(∫ z, d z^2 ∂μ) ≤ q*l*W*(W*l*(r j.1)^2+B) := by
      simpa only [he,l] using hVar
    refine ⟨fun z => 1600*d z,hDm.const_mul _,?_,?_,?_⟩
    · intro z
      refine ⟨by have := hD0 z; positivity, (mul_le_mul_of_nonneg_left (hDcap' z) (by norm_num)).trans ?_⟩
      have ht : min (1:ℝ) (j.2^3) ≤ 1 := min_le_left _ _
      have hB' := mul_le_mul_of_nonneg_left (min_le_left (cap/1600) (q/(r j.1*j.2))) hB
      have h₁ : W*q*l*r j.1*min 1 (j.2^3) ≤ W*q*l*y :=
        (mul_le_of_le_one_right (by positivity) ht).trans (mul_le_mul_of_nonneg_left hru (by positivity))
      unfold C₀
      nlinarith [h₁,hB']
    · intro z hz
      have hh' := mul_le_mul_of_nonneg_left (hDhit z hz) (by norm_num : (0:ℝ)≤1600)
      change 1600*(min (cap/1600) (q/(r j.1*j.2))*(∑ i∈Finset.univ.filter (hit j z), π i))
        ≤ 1600*d z at hh'
      rwa [←mul_assoc,mul_min_of_nonneg (a:=(1600:ℝ)) _ _ (by norm_num),
        show (1600:ℝ)*(cap/1600)=cap by ring,
        show (1600:ℝ)*(q/(r j.1*j.2))=1600*q/(r j.1*j.2) by ring] at hh'
    · simp_rw [mul_pow,integral_const_mul]
      unfold C₁
      rw [show (N:ℝ)*(1600^2*∫ z, d z^2 ∂μ)=1600^2*((N:ℝ)*(∫ z, d z^2 ∂μ)) by ring]
      have he' : q*l*W*(W*l*(r j.1)^2+B) ≤ q*l*W*(W*l*y^2+B) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hru 2) (by positivity)) B)
          (by positivity)
      exact (mul_le_mul_of_nonneg_left (hVar'.trans he') (show (0:ℝ)≤1600^2 by positivity)).trans_eq (by ring)
  choose D hDm hDcap hDhit hDvar using hClass
  let E := fun j z => if hj : j∈I then D j hj z else 0
  have hDm' (j) (hj : j∈I) : Measurable (E j) := by simpa only [E,dif_pos hj] using hDm j hj
  have hDbox (j) (hj : j∈I) (z) : 0 ≤ E j z ∧ E j z ≤ C₀ := by simpa only [E,dif_pos hj] using hDcap j hj z
  have hDvar' (j) (hj : j∈I) : (N:ℝ)*(∫ z, E j z^2 ∂μ) ≤ C₁ := by
    simpa only [E,dif_pos hj] using hDvar j hj
  obtain ⟨hSup,hVar⟩ := signed_tube_aggregate μ I E hDm' N C₀ C₁ hNpos.le hC₀ hC₁ hDbox hDvar'
  refine ⟨fun z => ∑ j∈I,E j z,Finset.measurable_sum I hDm',
    fun z => ⟨Finset.sum_nonneg fun j hj => (hDbox j hj z).1,hSup z⟩,?_,hVar⟩
  intro z hz
  refine (signed_near_replacement_envelope L χ hχ P Bs T pad Cf cf h hL ha hW
    hsmall hε hh hd y hy K hK R V hv π hπ x hx z (hXr z hz) cap hc).trans ?_
  change (∑ k∈Finset.range (K+1), ∑ u∈U k,
    min cap (1600*q/(r k*u))*(∑ i∈Finset.univ.filter (hit ⟨k,u⟩ z), π i)) ≤ ∑ j∈I, E j z
  rw [Finset.sum_sigma' (Finset.range (K+1)) U]
  refine Finset.sum_le_sum fun j hj => ?_
  rcases j with ⟨k,u⟩
  change min cap (1600*q/(r k*u))*(∑ i∈Finset.univ.filter (hit ⟨k,u⟩ z), π i) ≤ E ⟨k,u⟩ z
  rw [show E ⟨k,u⟩ z = D ⟨k,u⟩ hj z from dif_pos hj]
  exact hDhit ⟨k,u⟩ hj z hz

end ChaosF.S7
