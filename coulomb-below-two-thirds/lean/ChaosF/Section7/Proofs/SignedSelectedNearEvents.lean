module
public import ChaosF.Section7.Proofs.SignedPlacementNearTails
public import ChaosF.Section7.Proofs.SignedOutsideNearCostsMeas
public import ChaosF.Section7.Proofs.SignedLinearOutsideMeas
public import ChaosF.Section7.Proofs.SignedPlacementSelectionMeas
public import ChaosF.Section7.Proofs.SignedEverySelection

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical
open scoped ENNReal

/-- One event controls all three actual near costs for every prescribed
weight whose uncoloured mass and trimmed geometry pass the tests.
The choice of a certified survivor list may be nonmeasurable. -/
theorem signed_selected_near_events (T pad Cf cf : ℝ) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      ∀ {F : Pred} {N m : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) 
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (b : ℝ) (hb : 2*rr L ≤ b) (he : 0 < F.E.ε N) (hd : 0 < rr L)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (R : ℝ)
    (k₀ : ℕ) (hk₀ : b/rr L ≤ (2:ℝ)^k₀)
    (v : ℕ → ℕ) (hv : ∀ k∈Finset.range (k₀+1),
      2*(R+Cf*L.I.h) ≤ (2:ℝ)^(v k)*(b/(2:ℝ)^k/L.I.h))
    (hsmall : Cf*L.I.h^2 ≤ 1/24)
    (hR : 0 ≤ R),
      ∀ (ha : L.I.a ∈ paddedWindow F.E.T pad)
        (hWin : Icc L.I.a (L.I.a+L.I.h) ⊆ paddedWindow F.E.T pad),
      rr L ≤ 1 → rr L ≤ L.I.h → L.I.h ≤ u₀ → L.I.h ≤ 1 →
      ∀ W B p V t : ℝ, 0 ≤ W → 0 ≤ B → 0 < p → 0 < V → 0 < t →
      let r := fun k : ℕ => b/(2:ℝ)^k
      let U := fun k => (Finset.range (v k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
      let J := (Finset.range (k₀+1)).sigma U
      let l := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*L.I.h
      let q := charge N
      4*(J.card:ℝ)^2*(1600^2*q*l*W*(W*l*b^2+B)) ≤ V →
      let U₀ := fun w => outForce χ F.E.ζ (F.E.ε N) (rr L) w-outForce χ F.E.ζ (F.E.ε N) b w
      let X := fun z => (Metric.closedBall (0:Phase) R).indicator (signedKernelImpulse F L U₀ z)
      let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
      let E := Real.sqrt (2*V*t)+(2*((J.card:ℝ)*(1600*W*q*l*b+B*p)))*t/3
      ∀ {ι : Type} (I : Finset ι)
        (w : ι → (Fin (m+1) → Fin N) → (Fin (m+1) → Phase) → ℝ)
        (hw : ∀ a∈I, ∀ t, Measurable (w a t)) (hw₀ : ∀ a∈I, ∀ t z, 0≤w a t z),
      let Jt := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
      let π := fun a (Z : Config N) i => ∑ t∈Jt, if t 0=i then w a t (Z ∘ t) else 0
      let A := fun a => {Z : Config N | (∀ i, ‖Z i‖≤R) ∧ (∑ i, π a Z i)≤W ∧
        ∀ j∈J, ∀ z : Phase, ‖z‖≤R →
          ∑ i∈Finset.univ.filter (fun i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
            ‖(F.E.φ t L.I.a (Z i)).1-(F.E.φ t L.I.a z).1‖ ≤ 3*r j.1 ∧
            ‖(F.E.φ t L.I.a (Z i)).2-(F.E.φ t L.I.a z).2‖ ≤ 3*j.2), π a Z i ≤
          W*(l*(r j.1)^2*j.2*min 1 (j.2^3))+B}
      let f := fun (Z : Config N) i j => rproj p (X (Z i) (Z j))-∫ u, rproj p (X (Z i) u) ∂μ
      let g := fun (Z : Config N) i j => if p < ‖X (Z i) (Z j)‖ then p else 0
      let Y := fun a (Z : Config N) => ∑ t∈Jt, w a t (Z ∘ t)*
        ‖∑ j∈Finset.univ \ Finset.univ.image t, f Z (t 0) j‖
      let Y₂ := fun a (Z : Config N) => ∑ t∈Jt, w a t (Z ∘ t)*
        signedHuber p ‖(2:ℝ) • (∑ j∈Finset.univ \ Finset.univ.image t, f Z (t 0) j)‖
      let Y₃ := fun a (Z : Config N) => ∑ t∈Jt, w a t (Z ∘ t)*
        (∑ j∈Finset.univ \ Finset.univ.image t, g Z (t 0) j)
      ∀ δ : ℝ≥0∞, δ≠0 → δ≠∞ →
        let M₁ := (2:ℝ≥0∞)^(m+2)*(ENNReal.ofReal (W*(Real.sqrt 2*σ)+E)+
            ENNReal.ofReal (W*(2*(N:ℝ)*p))*δ)
        let M₂ := (2:ℝ≥0∞)^(m+5)*(ENNReal.ofReal (W*(2*σ^2)+(2*p)*E)+
            ENNReal.ofReal (W*(2*(N:ℝ)*p)^2)*δ)
        let M₃ := (2:ℝ≥0∞)^(m+2)*(ENNReal.ofReal (W*(σ^2/p)+E)+
            ENNReal.ofReal (W*((N:ℝ)*p))*δ)
        ∃ G : Set (Config N), MeasurableSet G ∧
          (Measure.pi fun _ : Fin N => μ) Gᶜ ≤
            (I.card:ℝ≥0∞)*(3*(ENNReal.ofReal (Real.exp (-t))/δ)) ∧
          ∀ Z∈G, ∀ a∈I, Z∈A a →
            ENNReal.ofReal (Y a Z) ≤ M₁ ∧ ENNReal.ofReal (Y₂ a Z) ≤ M₂ ∧ ENNReal.ofReal (Y₃ a Z) ≤ M₃ := by
  classical
  obtain ⟨C,u₀,hC,hu₀,hTail⟩ := signed_placement_near_tails_uniform T pad Cf cf
  refine ⟨C,u₀,hC,hu₀,?_⟩
  intro F N m L χ hχ P Bs h Λ hL b hb he hd μ hμprob K hK hμ R k₀ hk₀ v hv hsmall hR
  intro ha hWin hr₁ hrh hh₀ hh₁ W B p V t hW hB hp hV ht
  dsimp only
  intro hRate ι I w hw hw₀
  intro δ hδ hδtop
  try dsimp only
  let r := fun k : ℕ => b/(2:ℝ)^k
  let U := fun k => (Finset.range (v k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
  let J := (Finset.range (k₀+1)).sigma U
  let l := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*L.I.h
  let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
  let E := Real.sqrt (2*V*t)+(2*((J.card:ℝ)*(1600*W*charge N*l*b+B*p)))*t/3
  let Q := Metric.closedBall (0:Phase) R
  let U₀ := fun w => outForce χ F.E.ζ (F.E.ε N) (rr L) w-outForce χ F.E.ζ (F.E.ε N) b w
  let X := fun z => Q.indicator (signedKernelImpulse F L U₀ z)
  let Jt := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
  let π := fun a (Z : Config N) i => ∑ t∈Jt, if t 0=i then w a t (Z ∘ t) else 0
  let A := fun a => {Z : Config N | (∀ i, ‖Z i‖≤R) ∧ (∑ i, π a Z i)≤W ∧
        ∀ j∈J, ∀ z : Phase, ‖z‖≤R →
          ∑ i∈Finset.univ.filter (fun i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
            ‖(F.E.φ t L.I.a (Z i)).1-(F.E.φ t L.I.a z).1‖ ≤ 3*r j.1 ∧
            ‖(F.E.φ t L.I.a (Z i)).2-(F.E.φ t L.I.a z).2‖ ≤ 3*j.2), π a Z i ≤
          W*(l*(r j.1)^2*j.2*min 1 (j.2^3))+B}
  let f := fun (Z : Config N) i j => rproj p (X (Z i) (Z j))-∫ u, rproj p (X (Z i) u) ∂μ
  let g := fun (Z : Config N) i j => if p < ‖X (Z i) (Z j)‖ then p else 0
  let Y := fun a (Z : Config N) => ∑ t∈Jt, w a t (Z ∘ t)*
        ‖∑ j∈Finset.univ \ Finset.univ.image t, f Z (t 0) j‖
  let Y₂ := fun a (Z : Config N) => ∑ t∈Jt, w a t (Z ∘ t)*
        signedHuber p ‖(2:ℝ) • (∑ j∈Finset.univ \ Finset.univ.image t, f Z (t 0) j)‖
  let Y₃ := fun a (Z : Config N) => ∑ t∈Jt, w a t (Z ∘ t)*
        (∑ j∈Finset.univ \ Finset.univ.image t, g Z (t 0) j)
  let M₁ := (2:ℝ≥0∞)^(m+2)*(ENNReal.ofReal (W*(Real.sqrt 2*σ)+E)+
            ENNReal.ofReal (W*(2*(N:ℝ)*p))*δ)
  let M₂ := (2:ℝ≥0∞)^(m+5)*(ENNReal.ofReal (W*(2*σ^2)+(2*p)*E)+
            ENNReal.ofReal (W*(2*(N:ℝ)*p)^2)*δ)
  let M₃ := (2:ℝ≥0∞)^(m+2)*(ENNReal.ofReal (W*(σ^2/p)+E)+
            ENNReal.ofReal (W*((N:ℝ)*p))*δ)
  let U₁ := fun a => {Z | ENNReal.ofReal (Y a Z)≤M₁}
  let U₂ := fun a => {Z | ENNReal.ofReal (Y₂ a Z)≤M₂}
  let U₃ := fun a => {Z | ENNReal.ofReal (Y₃ a Z)≤M₃}
  let Good := fun a => U₁ a ∩ U₂ a ∩ U₃ a
  have hh : 0≤L.I.h := hd.le.trans hrh
  have hQ : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet
  have hQR (z) (hz : z∈Q) : ‖z.2‖≤R := (norm_snd_le z).trans (by simpa [Q] using hz)
  have hA a (ha' : a∈I) : MeasurableSet (A a) :=
    signed_placement_selection_measurable h.env.flow ha (by linarith) hWin J R W
      (fun j => 3*r j.1) (fun j => 3*j.2) (fun j => W*(l*(r j.1)^2*j.2*min 1 (j.2^3))+B)
      (w a) (hw a ha') (hw₀ a ha')
  have hX : Measurable (Function.uncurry X) := by
    have hU₀ := (xt_out_meas hχ h.env.cut he (rr L)).sub (xt_out_meas hχ h.env.cut he b)
    have hWin' : Icc L.I.a L.I.b ⊆ paddedWindow F.E.T pad :=
      fun u hu => hWin ⟨hu.1,by linarith [hu.2,hL.len]⟩
    have hm := (signed_kernel_impulse_meas (F:=F) L h.env.flow ha hWin' hL.order U₀ hU₀).indicator
      (measurable_snd hQ)
    convert hm using 1
    funext x
    by_cases hx : x.2∈Q <;> simp [X,Function.uncurry,hx]
  have hGood a (ha' : a∈I) : MeasurableSet (Good a) := by
    have h₁ := signed_linear_outside_meas (w a) (hw a ha') X hX μ p
    obtain ⟨h₂,h₃⟩ := signed_outside_near_costs_meas (w a) (hw a ha') X hX μ p
    exact ((measurableSet_le (ENNReal.measurable_ofReal.comp h₁) measurable_const).inter
      (measurableSet_le (ENNReal.measurable_ofReal.comp h₂) measurable_const)).inter
      (measurableSet_le (ENNReal.measurable_ofReal.comp h₃) measurable_const)
  let ν := Measure.pi fun _ : Fin N => μ
  let ε := ENNReal.ofReal (Real.exp (-t))/δ
  have hTail' a (ha' : a∈I) : ν (A a ∩ (Good a)ᶜ) ≤ 3*ε := by
    have hgeom Z (hZ : Z∈A a) :
        (∀ i, ‖(Z i).2‖≤R) ∧ (∑ i, π a Z i)≤W ∧
        ∀ k∈Finset.range (k₀+1), ∀ u∈U k, ∀ z∈Q,
          ∑ i∈Finset.univ.filter (fun i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
             ‖(F.E.φ t L.I.a (Z i)).1-(F.E.φ t L.I.a z).1‖ ≤ 3*r k ∧
             ‖(F.E.φ t L.I.a (Z i)).2-(F.E.φ t L.I.a z).2‖ ≤ 3*u), π a Z i ≤
          W*(l*(r k)^2*u*min 1 (u^3))+B := by
      refine ⟨fun i => (norm_snd_le (Z i)).trans (hZ.1 i),hZ.2.1,?_⟩
      intro k hk u hu z hz
      exact hZ.2.2 ⟨k,u⟩ (Finset.mem_sigma.mpr ⟨hk,hu⟩) z (by simpa [Q] using hz)
    have h₁ : (U₁ a)ᶜ = {Z | M₁ < ENNReal.ofReal (Y a Z)} := by ext z; simp [U₁,not_le]
    have h₂ : (U₂ a)ᶜ = {Z | M₂ < ENNReal.ofReal (Y₂ a Z)} := by ext z; simp [U₂,not_le]
    have h₃ : (U₃ a)ᶜ = {Z | M₃ < ENNReal.ofReal (Y₃ a Z)} := by ext z; simp [U₃,not_le]
    have hb' : ν (A a ∩ (U₁ a)ᶜ)≤ε ∧ ν (A a ∩ (U₂ a)ᶜ)≤ε ∧ ν (A a ∩ (U₃ a)ᶜ)≤ε := by
      rw [h₁,h₂,h₃]
      exact hTail L χ hχ P Bs h hL b hb he hd μ K hK hμ Q hQ R hQR k₀ hk₀ v hv hsmall
        (w a) (hw a ha') (hw₀ a ha') hR ha hWin hr₁ hrh hh₀ hh₁ W B p V t hW hB hp hV ht hRate
        (A a) (hA a ha') hgeom δ hδ hδtop
    unfold Good
    rw [compl_inter,compl_inter,inter_union_distrib_left,inter_union_distrib_left]
    exact (measure_union_le _ _).trans (((add_le_add (measure_union_le _ _) le_rfl).trans
      (add_le_add (add_le_add hb'.1 hb'.2.1) hb'.2.2)).trans_eq (by rw [show (3:ℝ≥0∞)=2+1 by norm_num,
        add_mul,two_mul,one_mul]))
  obtain ⟨G,hG,hGp,_,hGg⟩ := signed_every_selection ν I univ MeasurableSet.univ A Good hA hGood
    0 (3*ε) (by simp) (fun a ha' => by simpa using hTail' a ha')
  refine ⟨G,hG,(by simpa using hGp),?_⟩
  intro Z hZ a ha' hZa
  have hU := hGg Z hZ a ha' hZa
  exact ⟨hU.1.1,hU.1.2,hU.2⟩

end ChaosF.S7
