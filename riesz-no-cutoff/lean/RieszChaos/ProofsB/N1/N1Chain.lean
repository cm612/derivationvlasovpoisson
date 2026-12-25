module

public import RieszChaos.ProofsB.N1.N1Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval

namespace RieszChaos.N1

open RieszChaos

/-! ## Derivatives of the flow curves -/

/-- The Newton flow curve has derivative the Newton field at time `0`. -/
lemma hasDerivAt_S_curve {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {Z : Config N} (hZ : IsCollisionFree Z) :
    HasDerivAt (fun τ : ℝ => S τ Z) (rieszParticleField α Z) 0 := by
  have h := hS.deriv 0 Z hZ
  simpa [hS.zero Z] using h

lemma hasDerivAt_S_particle {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {Z : Config N} (hZ : IsCollisionFree Z) (r : Fin N) :
    HasDerivAt (fun τ : ℝ => (S τ Z) r) (rieszParticleField α Z r) 0 :=
  (hasDerivAt_pi.mp (hasDerivAt_S_curve hS hZ)) r

lemma hasDerivAt_S_position {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {Z : Config N} (hZ : IsCollisionFree Z) (r : Fin N) :
    HasDerivAt (fun τ : ℝ => position ((S τ Z) r)) (velocity (Z r)) 0 := by
  have h := hasDerivAt_S_particle hS hZ r
  have hf : HasFDerivAt (fun z : Phase => position z)
      (ContinuousLinearMap.fst ℝ Pos Pos) ((S 0 Z) r) :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt
  have h2 := hf.comp_hasDerivAt 0 h
  convert h2 using 1
  · ext τ; rfl
  · rfl

lemma hasDerivAt_S_velocity {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {Z : Config N} (hZ : IsCollisionFree Z) (r : Fin N) :
    HasDerivAt (fun τ : ℝ => velocity ((S τ Z) r)) (rieszAcceleration α Z r) 0 := by
  have h := hasDerivAt_S_particle hS hZ r
  have hf : HasFDerivAt (fun z : Phase => velocity z)
      (ContinuousLinearMap.snd ℝ Pos Pos) ((S 0 Z) r) :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt
  have h2 := hf.comp_hasDerivAt 0 h
  convert h2 using 1
  · ext τ; rfl
  · rfl

/-- The Vlasov characteristic curve `τ ↦ Φ_{s+τ,s} z` has derivative the
Vlasov field at `z` at `τ = 0` (for `s` in the interior of the profile
interval). -/
lemma hasDerivAt_vlasov_curve {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < T + 1) (z : Phase) :
    HasDerivAt (fun τ : ℝ => Φ (s + τ) s z) (vlasovField α f s z) 0 := by
  have hsI : s ∈ profileTimeInterval T := ⟨hs0.le, hs1.le⟩
  have hwit := hΦ.deriv s hsI s hsI z
  have hbase0 : HasDerivAt (fun r : ℝ => Φ r s z) (vlasovField α f s z) s := by
    have := hwit
    rw [hΦ.identity s hsI z] at this
    exact this.hasDerivAt (Icc_mem_nhds hs0 hs1)
  have htrans : HasDerivAt (fun τ : ℝ => s + τ) 1 0 := by
    simpa using (hasDerivAt_id (x := (0 : ℝ))).const_add s
  have hbase : HasDerivAt (fun r : ℝ => Φ r s z) (vlasovField α f s z) (s + 0) := by
    simpa using hbase0
  have hcomp := HasDerivAt.scomp (0 : ℝ) hbase htrans
  simpa [Function.comp_def, one_smul] using hcomp

/-! ## Pair-kernel chain rule -/

lemma hasDerivAt_pairP3_curve (p : ℝ → Phase → Phase → ℝ)
    {s : ℝ} {w w' : Phase}
    (hp : DifferentiableAt ℝ (pairP3 p) (s, w, w'))
    {c : ℝ → ℝ × Phase × Phase} {c' : ℝ × Phase × Phase}
    (hc : HasDerivAt c c' 0) (hc0 : c 0 = (s, w, w')) :
    HasDerivAt (fun τ : ℝ => p (c τ).1 (c τ).2.1 (c τ).2.2)
      (fderiv ℝ (pairP3 p) (s, w, w') c') 0 := by
  have hpt : HasFDerivAt (pairP3 p) (fderiv ℝ (pairP3 p) (s, w, w')) (c 0) := by
    rw [hc0]; exact hp.hasFDerivAt
  have hcomp := hpt.comp_hasDerivAt 0 hc
  simpa [pairP3, Function.comp_def] using hcomp

/-- `D_N p_{ij}` along the Newton flow. -/
lemma DN_pairObservable {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {Z : Config N} (hZ : IsCollisionFree Z)
    {p : ℝ → Phase → Phase → ℝ} {i j : Fin N} {s : ℝ}
    (hp : DifferentiableAt ℝ (pairP3 p) (s, Z i, Z j)) :
    DN S (pairObservable p i j) s Z =
      fderiv ℝ (pairP3 p) (s, Z i, Z j)
        (1, rieszParticleField α Z i, rieszParticleField α Z j) := by
  unfold DN pairObservable
  have htime : HasDerivAt (fun τ : ℝ => s + τ) 1 0 := by
    simpa using (hasDerivAt_id (x := (0 : ℝ))).const_add s
  have hi := hasDerivAt_S_particle hS hZ i
  have hj := hasDerivAt_S_particle hS hZ j
  have hcurve : HasDerivAt (fun τ : ℝ => (s + τ, (S τ Z) i, (S τ Z) j))
      (1, rieszParticleField α Z i, rieszParticleField α Z j) 0 :=
    htime.prodMk (hi.prodMk hj)
  have hc := hasDerivAt_pairP3_curve p hp hcurve (by simp [hS.zero Z])
  simpa using hc.deriv

/-- `D_0 p_{ij}` along the independent Vlasov characteristics. -/
lemma D0_pairObservable {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {Z : Config N} {p : ℝ → Phase → Phase → ℝ} {i j : Fin N} {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < T + 1)
    (hp : DifferentiableAt ℝ (pairP3 p) (s, Z i, Z j)) :
    D0 Φ (pairObservable p i j) s Z = D0Kernel α f p s (Z i) (Z j) := by
  unfold D0 pairObservable D0Kernel
  have htime : HasDerivAt (fun τ : ℝ => s + τ) 1 0 := by
    simpa using (hasDerivAt_id (x := (0 : ℝ))).const_add s
  have hi := hasDerivAt_vlasov_curve hΦ hs0 hs1 (Z i)
  have hj := hasDerivAt_vlasov_curve hΦ hs0 hs1 (Z j)
  have hcurve : HasDerivAt (fun τ : ℝ => (s + τ, Φ (s + τ) s (Z i), Φ (s + τ) s (Z j)))
      (1, vlasovField α f s (Z i), vlasovField α f s (Z j)) 0 :=
    htime.prodMk (hi.prodMk hj)
  have hsI : s ∈ profileTimeInterval T := ⟨hs0.le, hs1.le⟩
  have hc := hasDerivAt_pairP3_curve p hp hcurve
    (by simp [hΦ.identity s hsI])
  simpa using hc.deriv

/-- `D_N p^+_{ij}` along the Newton flow, for an arbitrary derivative `DT`
of the translation curve. -/
lemma DN_shiftedPairObservable {N : ℕ} {α : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {Z : Config N} (hZ : IsCollisionFree Z)
    {R : ℝ → Phase → Phase → Pos} {L : ℝ} {p : ℝ → Phase → Phase → ℝ}
    {i j k : Fin N} {s : ℝ} {DT : Pos}
    (hp : DifferentiableAt ℝ (pairP3 p)
      (s, velShift (Z i) (shiftT Φ R L i k s Z), Z j))
    (ht : HasDerivAt (fun τ : ℝ => shiftT Φ R L i k (s + τ) (S τ Z)) DT 0) :
    DN S (fun t' W => shiftedPairObservable Φ p R L i j k t' W) s Z =
      fderiv ℝ (pairP3 p)
        (s, velShift (Z i) (shiftT Φ R L i k s Z), Z j)
        (1, (velocity (Z i), rieszAcceleration α Z i + DT),
            rieszParticleField α Z j) := by
  unfold DN shiftedPairObservable
  have htime : HasDerivAt (fun τ : ℝ => s + τ) 1 0 := by
    simpa using (hasDerivAt_id (x := (0 : ℝ))).const_add s
  have hi_pos := hasDerivAt_S_position hS hZ i
  have hi_vel := hasDerivAt_S_velocity hS hZ i
  have hvelsum : HasDerivAt (fun τ : ℝ => velocity ((S τ Z) i) +
      shiftT Φ R L i k (s + τ) (S τ Z))
      (rieszAcceleration α Z i + DT) 0 := hi_vel.add ht
  have hshift : HasDerivAt
      (fun τ : ℝ => velShift ((S τ Z) i) (shiftT Φ R L i k (s + τ) (S τ Z)))
      (velocity (Z i), rieszAcceleration α Z i + DT) 0 :=
    hi_pos.prodMk hvelsum
  have hj := hasDerivAt_S_particle hS hZ j
  have hcurve : HasDerivAt
      (fun τ : ℝ => (s + τ,
        velShift ((S τ Z) i) (shiftT Φ R L i k (s + τ) (S τ Z)), (S τ Z) j))
      (1, (velocity (Z i), rieszAcceleration α Z i + DT), rieszParticleField α Z j) 0 :=
    htime.prodMk (hshift.prodMk hj)
  have hc := hasDerivAt_pairP3_curve p hp hcurve (by simp [hS.zero Z])
  simpa using hc.deriv


/-- The Newton-flow curve of the pair observable `p_{ij}`. -/
lemma hasDerivAt_pairObservable_curve {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {Z : Config N} (hZ : IsCollisionFree Z)
    {p : ℝ → Phase → Phase → ℝ} {i j : Fin N} {s : ℝ}
    (hp : DifferentiableAt ℝ (pairP3 p) (s, Z i, Z j)) :
    HasDerivAt (fun τ : ℝ => pairObservable p i j (s + τ) (S τ Z))
      (fderiv ℝ (pairP3 p) (s, Z i, Z j)
        (1, rieszParticleField α Z i, rieszParticleField α Z j)) 0 := by
  have htime : HasDerivAt (fun τ : ℝ => s + τ) 1 0 := by
    simpa using (hasDerivAt_id (x := (0 : ℝ))).const_add s
  have hi := hasDerivAt_S_particle hS hZ i
  have hj := hasDerivAt_S_particle hS hZ j
  have hcurve : HasDerivAt (fun τ : ℝ => (s + τ, (S τ Z) i, (S τ Z) j))
      (1, rieszParticleField α Z i, rieszParticleField α Z j) 0 :=
    htime.prodMk (hi.prodMk hj)
  have hc := hasDerivAt_pairP3_curve p hp hcurve (by simp [hS.zero Z])
  simpa [pairObservable] using hc

/-- The Newton-flow curve of the shifted pair observable `p^+_{ij}`. -/
lemma hasDerivAt_shiftedPairObservable_curve {N : ℕ} {α : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {Z : Config N} (hZ : IsCollisionFree Z)
    {R : ℝ → Phase → Phase → Pos} {L : ℝ} {p : ℝ → Phase → Phase → ℝ}
    {i j k : Fin N} {s : ℝ} {DT : Pos}
    (hp : DifferentiableAt ℝ (pairP3 p)
      (s, velShift (Z i) (shiftT Φ R L i k s Z), Z j))
    (ht : HasDerivAt (fun τ : ℝ => shiftT Φ R L i k (s + τ) (S τ Z)) DT 0) :
    HasDerivAt (fun τ : ℝ =>
      shiftedPairObservable Φ p R L i j k (s + τ) (S τ Z))
      (fderiv ℝ (pairP3 p)
        (s, velShift (Z i) (shiftT Φ R L i k s Z), Z j)
        (1, (velocity (Z i), rieszAcceleration α Z i + DT),
            rieszParticleField α Z j)) 0 := by
  have htime : HasDerivAt (fun τ : ℝ => s + τ) 1 0 := by
    simpa using (hasDerivAt_id (x := (0 : ℝ))).const_add s
  have hi_pos := hasDerivAt_S_position hS hZ i
  have hi_vel := hasDerivAt_S_velocity hS hZ i
  have hvelsum : HasDerivAt (fun τ : ℝ => velocity ((S τ Z) i) +
      shiftT Φ R L i k (s + τ) (S τ Z))
      (rieszAcceleration α Z i + DT) 0 := hi_vel.add ht
  have hshift : HasDerivAt
      (fun τ : ℝ => velShift ((S τ Z) i) (shiftT Φ R L i k (s + τ) (S τ Z)))
      (velocity (Z i), rieszAcceleration α Z i + DT) 0 :=
    hi_pos.prodMk hvelsum
  have hj := hasDerivAt_S_particle hS hZ j
  have hcurve : HasDerivAt
      (fun τ : ℝ => (s + τ,
        velShift ((S τ Z) i) (shiftT Φ R L i k (s + τ) (S τ Z)), (S τ Z) j))
      (1, (velocity (Z i), rieszAcceleration α Z i + DT), rieszParticleField α Z j) 0 :=
    htime.prodMk (hshift.prodMk hj)
  have hc := hasDerivAt_pairP3_curve p hp hcurve (by simp [hS.zero Z])
  simpa [shiftedPairObservable] using hc

/-! ## Decomposition of the pair-kernel derivative into partials -/

lemma fderiv_pairP3_firstVel (p : ℝ → Phase → Phase → ℝ) {s : ℝ} {w w' : Phase}
    (hp : DifferentiableAt ℝ (pairP3 p) (s, w, w')) (δ : Pos) :
    fderiv ℝ (pairP3 p) (s, w, w') (0, ((0 : Pos), δ), ((0 : Pos), (0 : Pos))) =
      firstVelDeriv p s w w' δ := by
  let J : Phase →L[ℝ] (ℝ × Phase × Phase) :=
    (0 : Phase →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.id ℝ Phase).prod (0 : Phase →L[ℝ] Phase))
  have hJ : HasFDerivAt (fun z : Phase => (s, z, w')) J w := by
    have h1 : HasFDerivAt (fun _ : Phase => s) (0 : Phase →L[ℝ] ℝ) w := hasFDerivAt_const s w
    have h2 : HasFDerivAt (fun z : Phase => z) (ContinuousLinearMap.id ℝ Phase) w :=
      hasFDerivAt_id w
    have h3 : HasFDerivAt (fun _ : Phase => w') (0 : Phase →L[ℝ] Phase) w :=
      hasFDerivAt_const w' w
    exact h1.prodMk (h2.prodMk h3)
  have hcomp : HasFDerivAt (fun z : Phase => p s z w')
      ((fderiv ℝ (pairP3 p) (s, w, w')).comp J) w := by
    have hp' : HasFDerivAt (pairP3 p) (fderiv ℝ (pairP3 p) (s, w, w')) (s, w, w') :=
      hp.hasFDerivAt
    have hcc := hp'.comp w hJ
    simpa [pairP3, Function.comp_def] using hcc
  have hfd : fderiv ℝ (fun z : Phase => p s z w') w =
      (fderiv ℝ (pairP3 p) (s, w, w')).comp J := hcomp.fderiv
  have hval := congrArg (fun L : Phase →L[ℝ] ℝ => L ((0 : Pos), δ)) hfd
  simp only [ContinuousLinearMap.comp_apply] at hval
  change (fderiv ℝ (pairP3 p) (s, w, w')) (J ((0 : Pos), δ)) =
    (firstVelDeriv p s w w') δ
  rw [← hval]
  rfl

lemma fderiv_pairP3_firstPos (p : ℝ → Phase → Phase → ℝ) {s : ℝ} {w w' : Phase}
    (hp : DifferentiableAt ℝ (pairP3 p) (s, w, w')) (δ : Pos) :
    fderiv ℝ (pairP3 p) (s, w, w') (0, (δ, (0 : Pos)), ((0 : Pos), (0 : Pos))) =
      firstPosDeriv p s w w' δ := by
  let J : Phase →L[ℝ] (ℝ × Phase × Phase) :=
    (0 : Phase →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.id ℝ Phase).prod (0 : Phase →L[ℝ] Phase))
  have hJ : HasFDerivAt (fun z : Phase => (s, z, w')) J w := by
    have h1 : HasFDerivAt (fun _ : Phase => s) (0 : Phase →L[ℝ] ℝ) w := hasFDerivAt_const s w
    have h2 : HasFDerivAt (fun z : Phase => z) (ContinuousLinearMap.id ℝ Phase) w :=
      hasFDerivAt_id w
    have h3 : HasFDerivAt (fun _ : Phase => w') (0 : Phase →L[ℝ] Phase) w :=
      hasFDerivAt_const w' w
    exact h1.prodMk (h2.prodMk h3)
  have hcomp : HasFDerivAt (fun z : Phase => p s z w')
      ((fderiv ℝ (pairP3 p) (s, w, w')).comp J) w := by
    have hp' : HasFDerivAt (pairP3 p) (fderiv ℝ (pairP3 p) (s, w, w')) (s, w, w') :=
      hp.hasFDerivAt
    have hcc := hp'.comp w hJ
    simpa [pairP3, Function.comp_def] using hcc
  have hfd : fderiv ℝ (fun z : Phase => p s z w') w =
      (fderiv ℝ (pairP3 p) (s, w, w')).comp J := hcomp.fderiv
  have hval := congrArg (fun L : Phase →L[ℝ] ℝ => L (δ, (0 : Pos))) hfd
  simp only [ContinuousLinearMap.comp_apply] at hval
  change (fderiv ℝ (pairP3 p) (s, w, w')) (J (δ, (0 : Pos))) =
    (firstPosDeriv p s w w') δ
  rw [← hval]
  rfl

lemma fderiv_pairP3_secondVel (p : ℝ → Phase → Phase → ℝ) {s : ℝ} {w w' : Phase}
    (hp : DifferentiableAt ℝ (pairP3 p) (s, w, w')) (δ : Pos) :
    fderiv ℝ (pairP3 p) (s, w, w') (0, ((0 : Pos), (0 : Pos)), ((0 : Pos), δ)) =
      secondVelDeriv p s w w' δ := by
  let J : Phase →L[ℝ] (ℝ × Phase × Phase) :=
    (0 : Phase →L[ℝ] ℝ).prod
      ((0 : Phase →L[ℝ] Phase).prod (ContinuousLinearMap.id ℝ Phase))
  have hJ : HasFDerivAt (fun z : Phase => (s, w, z)) J w' := by
    have h1 : HasFDerivAt (fun _ : Phase => s) (0 : Phase →L[ℝ] ℝ) w' := hasFDerivAt_const s w'
    have h2 : HasFDerivAt (fun _ : Phase => w) (0 : Phase →L[ℝ] Phase) w' :=
      hasFDerivAt_const w w'
    have h3 : HasFDerivAt (fun z : Phase => z) (ContinuousLinearMap.id ℝ Phase) w' :=
      hasFDerivAt_id w'
    exact h1.prodMk (h2.prodMk h3)
  have hcomp : HasFDerivAt (fun z : Phase => p s w z)
      ((fderiv ℝ (pairP3 p) (s, w, w')).comp J) w' := by
    have hp' : HasFDerivAt (pairP3 p) (fderiv ℝ (pairP3 p) (s, w, w')) (s, w, w') :=
      hp.hasFDerivAt
    have hcc := hp'.comp w' hJ
    simpa [pairP3, Function.comp_def] using hcc
  have hfd : fderiv ℝ (fun z : Phase => p s w z) w' =
      (fderiv ℝ (pairP3 p) (s, w, w')).comp J := hcomp.fderiv
  have hval := congrArg (fun L : Phase →L[ℝ] ℝ => L ((0 : Pos), δ)) hfd
  simp only [ContinuousLinearMap.comp_apply] at hval
  change (fderiv ℝ (pairP3 p) (s, w, w')) (J ((0 : Pos), δ)) =
    (secondVelDeriv p s w w') δ
  rw [← hval]
  rfl

/-- Decomposition of `fderiv (pairP3 p)` on a pure phase-difference vector:
position and velocity in the first slot, velocity in the second slot. -/
lemma fderiv_pairP3_phaseDiff (p : ℝ → Phase → Phase → ℝ) {s : ℝ} {w w' : Phase}
    (hp : DifferentiableAt ℝ (pairP3 p) (s, w, w')) (δx δv δv' : Pos) :
    fderiv ℝ (pairP3 p) (s, w, w')
        ((0 : ℝ), ((δx, δv) : Phase), (((0 : Pos), δv') : Phase)) =
      firstPosDeriv p s w w' δx + firstVelDeriv p s w w' δv +
        secondVelDeriv p s w w' δv' := by
  have hsplit : ((0 : ℝ), ((δx, δv) : Phase), (((0 : Pos), δv') : Phase)) =
      (((0 : ℝ), ((δx, (0 : Pos)) : Phase), (((0 : Pos), (0 : Pos)) : Phase)) +
       ((0 : ℝ), (((0 : Pos), δv) : Phase), (((0 : Pos), (0 : Pos)) : Phase)) +
       ((0 : ℝ), (((0 : Pos), (0 : Pos)) : Phase), (((0 : Pos), δv') : Phase))) := by
    simp
  have h := congrArg (fderiv ℝ (pairP3 p) (s, w, w')) hsplit
  simp only [map_add] at h
  rw [fderiv_pairP3_firstPos p hp δx,
      fderiv_pairP3_firstVel p hp δv,
      fderiv_pairP3_secondVel p hp δv'] at h
  exact h

end RieszChaos.N1
