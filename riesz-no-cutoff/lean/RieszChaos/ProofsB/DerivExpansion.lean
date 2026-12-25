module

public import RieszChaos.ProofsB.BackwardAction
public import RieszChaos.ProofsB.BackwardGenerator
public import RieszChaos.ProofsB.BackwardFlowBounds
public import RieszChaos.Loss.PathLossBackwardDefs
public import RieszChaos.Setting.Empirical
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.ParticleFlow

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

noncomputable section

/-- Physical-frame test `b_s(z) = a_s(Φ_{0,s} z)`. -/
def plPhysTest (Φ : ℝ → ℝ → Phase → Phase) (a : ℝ → Phase → ℝ) (s : ℝ) :
    Phase → ℝ :=
  fun z => a s (Φ 0 s z)

/-- Joint function `(t,z) ↦ a_t(Φ_{0,t} z)`. -/
def plGT (Φ : ℝ → ℝ → Phase → Phase) (a : ℝ → Phase → ℝ) : ℝ × Phase → ℝ :=
  fun p => a p.1 (Φ 0 p.1 p.2)

lemma plGT_contDiffOn {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hframe : IsVlasovFrame 2 T f Φ) (ha : IsBackwardTest 2 T f Φ a) :
    ContDiffOn ℝ 1 (plGT Φ a) (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
  have h1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => p.1)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    contDiffOn_fst
  have h2 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    hframe.characteristics.contDiffOn_backward
  have hmap : ContDiffOn ℝ 1 (fun p : ℝ × Phase => (p.1, Φ 0 p.1 p.2))
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := h1.prodMk h2
  have hcomp := ha.contDiffOn.comp hmap (fun p hp => ⟨hp.1, mem_univ _⟩)
  unfold plGT
  exact hcomp

lemma pl_uniqueDiff_profile {T : ℝ} (hT : 0 < T) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    UniqueDiffWithinAt ℝ (profileTimeInterval T) s := by
  exact (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)).uniqueDiffWithinAt hs

lemma pl_particle_path_hasDerivWithinAt {N : ℕ} {T s : ℝ} {Z : Config N}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    (hZ : IsCollisionFree Z) (i : Fin N) :
    HasDerivWithinAt (fun t : ℝ => (S (t - s) Z) i)
      (rieszParticleField 2 Z i) (profileTimeInterval T) s := by
  have hshift : HasDerivAt (fun t : ℝ => t - s) (1 : ℝ) s := by
    simpa using (hasDerivAt_id s).sub_const s
  have h0 : HasDerivAt (fun r : ℝ => S r Z) (rieszParticleField 2 (S 0 Z)) 0 :=
    hS.deriv 0 Z hZ
  have hcomp : HasDerivAt (fun t : ℝ => S (t - s) Z) (rieszParticleField 2 Z) s := by
    have h0' : HasDerivAt (fun r : ℝ => S r Z) (rieszParticleField 2 (S 0 Z)) (s - s) := by
      simpa using h0
    have h := h0'.scomp (h := fun t : ℝ => t - s) s hshift
    simpa [hS.zero, Function.comp_def] using h
  have hcoord : HasDerivAt (fun t : ℝ => (S (t - s) Z) i)
      (rieszParticleField 2 Z i) s :=
    (hasDerivAt_pi.mp hcomp) i
  exact hcoord.hasDerivWithinAt

lemma plPhysTest_contDiff {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hframe : IsVlasovFrame 2 T f Φ) (ha : IsBackwardTest 2 T f Φ a)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (plPhysTest Φ a s) := by
  obtain ⟨A, hA⟩ := ha.bounded
  have ha1 : ContDiff ℝ 1 (a s) := (hA s hs).2.1
  have hΦ1 : ContDiff ℝ 1 (fun z : Phase => Φ 0 s z) := bp_flow_back_contDiff hframe hs
  exact ha1.comp hΦ1

lemma plGT_dir_vlasov_eq_bp {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z : Phase) :
    fderivWithin ℝ (plGT Φ a)
        (profileTimeInterval T ×ˢ (univ : Set Phase)) (s, z)
        (1, vlasovField 2 f s z)
      = bp_act f Φ s (a s) (Φ 0 s z) := by
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  set Sset : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (univ : Set Phase) with hSset
  have hG : ContDiffOn ℝ 1 (plGT Φ a) Sset := plGT_contDiffOn hframe ha
  have hGdiff : DifferentiableWithinAt ℝ (plGT Φ a) Sset (s, z) :=
    (hG.contDiffWithinAt ⟨hsT, mem_univ _⟩).differentiableWithinAt one_ne_zero
  have hGdir : HasFDerivWithinAt (plGT Φ a)
      (fderivWithin ℝ (plGT Φ a) Sset (s, z)) Sset (s, z) :=
    hGdiff.hasFDerivWithinAt
  have hderΦ : HasDerivWithinAt (fun t : ℝ => Φ t s z)
      (vlasovField 2 f s (Φ s s z)) (profileTimeInterval T) s :=
    hframe.characteristics.deriv s hsT s hsT z
  have hderΦ' : HasDerivWithinAt (fun t : ℝ => Φ t s z)
      (vlasovField 2 f s z) (profileTimeInterval T) s := by
    simpa [hframe.characteristics.identity s hsT z] using hderΦ
  have hpath : HasDerivWithinAt (fun t : ℝ => (t, Φ t s z))
      ((1 : ℝ), vlasovField 2 f s z) (profileTimeInterval T) s :=
    (hasDerivAt_id s).hasDerivWithinAt.prodMk hderΦ'
  have hmaps : MapsTo (fun t : ℝ => (t, Φ t s z))
      (profileTimeInterval T) Sset := fun t ht => ⟨ht, mem_univ _⟩
  have hdir' : HasFDerivWithinAt (plGT Φ a)
      (fderivWithin ℝ (plGT Φ a) Sset (s, z)) Sset
      ((fun t : ℝ => (t, Φ t s z)) s) := by
    simpa [hframe.characteristics.identity s hsT z] using hGdir
  have hcomp := hdir'.comp_hasDerivWithinAt s hpath hmaps
  have hcomp' : HasDerivWithinAt (fun t : ℝ => plGT Φ a (t, Φ t s z))
      (fderivWithin ℝ (plGT Φ a) Sset (s, z) (1, vlasovField 2 f s z))
      (profileTimeInterval T) s := by
    simpa [Function.comp_def] using hcomp
  have hact : HasDerivWithinAt (fun t : ℝ => a t (Φ 0 s z))
      (bp_act f Φ s (a s) (Φ 0 s z)) (profileTimeInterval T) s := by
    simpa [bp_act] using ha.equation s hsT (Φ 0 s z)
  have hact' : HasDerivWithinAt (fun t : ℝ => plGT Φ a (t, Φ t s z))
      (bp_act f Φ s (a s) (Φ 0 s z)) (profileTimeInterval T) s := by
    refine hact.congr ?_ ?_
    · intro t ht
      change a t (Φ 0 t (Φ t s z)) = a t (Φ 0 s z)
      rw [hframe.characteristics.composition 0 h0 t ht s hsT z]
    · change a s (Φ 0 s (Φ s s z)) = a s (Φ 0 s z)
      rw [hframe.characteristics.identity s hsT z]
  have hu := pl_uniqueDiff_profile hbase.hT hsT
  have e1 := hcomp'.derivWithin hu
  have e2 := hact'.derivWithin hu
  rw [← e1, e2]

lemma plGT_dir_vertical_eq {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z w : Phase) :
    fderivWithin ℝ (plGT Φ a)
        (profileTimeInterval T ×ˢ (univ : Set Phase)) (s, z) (0, w)
      = fderiv ℝ (plPhysTest Φ a s) z w := by
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  set Sset : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (univ : Set Phase) with hSset
  have hG : ContDiffOn ℝ 1 (plGT Φ a) Sset := plGT_contDiffOn hframe ha
  have hGdiff : DifferentiableWithinAt ℝ (plGT Φ a) Sset (s, z) :=
    (hG.contDiffWithinAt ⟨hsT, mem_univ _⟩).differentiableWithinAt one_ne_zero
  have hGdir : HasFDerivWithinAt (plGT Φ a)
      (fderivWithin ℝ (plGT Φ a) Sset (s, z)) Sset (s, z) :=
    hGdiff.hasFDerivWithinAt
  have hline : HasDerivAt (fun h : ℝ => (s, z + h • w))
      ((0 : ℝ), w) (0 : ℝ) := by
    have hz : HasDerivAt (fun h : ℝ => z + h • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w |>.const_add z
    exact (hasDerivAt_const (0 : ℝ) s).prodMk hz
  have hmaps : ∀ᶠ h : ℝ in nhds 0, (s, z + h • w) ∈ Sset := by
    exact Filter.Eventually.of_forall fun h => ⟨hsT, mem_univ _⟩
  have hGdir' : HasFDerivWithinAt (plGT Φ a)
      (fderivWithin ℝ (plGT Φ a) Sset (s, z)) Sset (s, z + (0 : ℝ) • w) := by
    simpa using hGdir
  have hGcomp := hGdir'.comp_hasDerivAt 0 hline hmaps
  -- rewrite composition to the slice
  have hslice : HasDerivAt (fun h : ℝ => plPhysTest Φ a s (z + h • w))
      (fderiv ℝ (plPhysTest Φ a s) z w) 0 := by
    have hb : DifferentiableAt ℝ (plPhysTest Φ a s) z :=
      ((plPhysTest_contDiff hframe ha hsT).differentiable one_ne_zero) z
    have hz : HasDerivAt (fun h : ℝ => z + h • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w |>.const_add z
    have hb' : HasFDerivAt (plPhysTest Φ a s) (fderiv ℝ (plPhysTest Φ a s) z)
        ((fun h : ℝ => z + h • w) 0) := by
      simpa using hb.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f := fun h : ℝ => z + h • w)
      (l := plPhysTest Φ a s) 0 hb' hz
  have hGcomp' : HasDerivAt (fun h : ℝ => plPhysTest Φ a s (z + h • w))
      (fderivWithin ℝ (plGT Φ a) Sset (s, z) (0, w)) 0 := by
    simpa [Function.comp_def, plGT, plPhysTest, hSset] using hGcomp
  have hu : UniqueDiffWithinAt ℝ (univ : Set ℝ) (0 : ℝ) := uniqueDiffWithinAt_univ
  have e1 : derivWithin (fun h : ℝ => plPhysTest Φ a s (z + h • w)) univ 0 =
      fderivWithin ℝ (plGT Φ a) Sset (s, z) (0, w) :=
    hGcomp'.hasDerivWithinAt.derivWithin hu
  have e2 : derivWithin (fun h : ℝ => plPhysTest Φ a s (z + h • w)) univ 0 =
      fderiv ℝ (plPhysTest Φ a s) z w :=
    hslice.hasDerivWithinAt.derivWithin hu
  rw [derivWithin_univ] at e1 e2
  rw [← e1, e2]


lemma plGT_particle_hasDerivWithinAt {N : ℕ} {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {Z : Config N} (hZ : IsCollisionFree Z)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (i : Fin N) :
    HasDerivWithinAt (fun t : ℝ => plGT Φ a (t, (S (t - s) Z) i))
      (fderivWithin ℝ (plGT Φ a)
        (profileTimeInterval T ×ˢ (univ : Set Phase)) (s, Z i)
        (1, rieszParticleField 2 Z i)) (profileTimeInterval T) s := by
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  set Sset : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (univ : Set Phase) with hSset
  have hG : ContDiffOn ℝ 1 (plGT Φ a) Sset := plGT_contDiffOn hframe ha
  have hmem : (s, Z i) ∈ Sset := ⟨hsT, mem_univ _⟩
  have hGdiff : DifferentiableWithinAt ℝ (plGT Φ a) Sset (s, Z i) :=
    (hG.contDiffWithinAt hmem).differentiableWithinAt one_ne_zero
  have hGdir : HasFDerivWithinAt (plGT Φ a)
      (fderivWithin ℝ (plGT Φ a) Sset (s, Z i)) Sset (s, Z i) :=
    hGdiff.hasFDerivWithinAt
  have hscoord : HasDerivWithinAt (fun t : ℝ => (S (t - s) Z) i)
      (rieszParticleField 2 Z i) (profileTimeInterval T) s :=
    pl_particle_path_hasDerivWithinAt hS hZ i
  have hpath : HasDerivWithinAt (fun t : ℝ => (t, (S (t - s) Z) i))
      ((1 : ℝ), rieszParticleField 2 Z i) (profileTimeInterval T) s :=
    (hasDerivAt_id s).hasDerivWithinAt.prodMk hscoord
  have hmaps : MapsTo (fun t : ℝ => (t, (S (t - s) Z) i))
      (profileTimeInterval T) Sset := fun t ht => ⟨ht, mem_univ _⟩
  have hGdir' : HasFDerivWithinAt (plGT Φ a)
      (fderivWithin ℝ (plGT Φ a) Sset (s, Z i)) Sset
      ((fun t : ℝ => (t, (S (t - s) Z) i)) s) := by
    simpa [hS.zero] using hGdir
  have hcomp := hGdir'.comp_hasDerivWithinAt s hpath hmaps
  simpa [Function.comp_def, hSset, plGT] using hcomp

lemma plGT_particle_deriv_eq {N : ℕ} {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {Z : Config N} (hZ : IsCollisionFree Z)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (i : Fin N) :
    HasDerivWithinAt (fun t : ℝ => plGT Φ a (t, (S (t - s) Z) i))
      (bp_act f Φ s (a s) (Φ 0 s (Z i)) +
        fderiv ℝ (plPhysTest Φ a s) (Z i)
          (rieszParticleField 2 Z i - vlasovField 2 f s (Z i)))
      (profileTimeInterval T) s := by
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have hbase_ := hbase
  have hraw := plGT_particle_hasDerivWithinAt hbase_ hframe ha hS hZ hs i
  set Sset : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (univ : Set Phase) with hSset
  have hsplit : fderivWithin ℝ (plGT Φ a) Sset (s, Z i)
        (1, rieszParticleField 2 Z i)
      = bp_act f Φ s (a s) (Φ 0 s (Z i)) +
        fderiv ℝ (plPhysTest Φ a s) (Z i)
          (rieszParticleField 2 Z i - vlasovField 2 f s (Z i)) := by
    have hvec : ((1 : ℝ), rieszParticleField 2 Z i)
        = ((1 : ℝ), vlasovField 2 f s (Z i)) +
          ((0 : ℝ), rieszParticleField 2 Z i - vlasovField 2 f s (Z i)) := by
      simpa using (add_sub_cancel ((1 : ℝ), vlasovField 2 f s (Z i))
        ((1 : ℝ), rieszParticleField 2 Z i)).symm
    rw [hvec, map_add]
    rw [plGT_dir_vlasov_eq_bp hbase_ hframe ha hs (Z i)]
    rw [plGT_dir_vertical_eq hbase_ hframe ha hs (Z i)]
  rwa [hsplit] at hraw

/-- Empirical field in pulled-back fixed-frame variables. -/
noncomputable def plFieldObs {N : ℕ} (Φ : ℝ → ℝ → Phase → Phase)
    (a : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  pulledBackEmpiricalField (backwardCharacteristic Φ) t (a t) Z

lemma plFieldObs_eq_sum {N : ℕ} (Φ : ℝ → ℝ → Phase → Phase)
    (a : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) :
    plFieldObs Φ a t Z =
      (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin N, plGT Φ a (t, Z i) := by
  unfold plFieldObs pulledBackEmpiricalField empiricalField vlasovPullback
    backwardCharacteristic plGT
  rfl

/-- Space-time Newton transport derivative of the pulled-back empirical field. -/
noncomputable def plTransportDeriv {N : ℕ} (T : ℝ)
    (S : ℝ → Config N → Config N) (Φ : ℝ → ℝ → Phase → Phase)
    (a : ℝ → Phase → ℝ) (s : ℝ) (Z : Config N) : ℝ :=
  derivWithin (fun t : ℝ => plFieldObs Φ a t (S (t - s) Z))
    (profileTimeInterval T) s

lemma plTransportDeriv_hasDerivWithinAt {N : ℕ} {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {Z : Config N} (hZ : IsCollisionFree Z)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun t : ℝ => plFieldObs Φ a t (S (t - s) Z))
      ((N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin N,
        (bp_act f Φ s (a s) (Φ 0 s (Z i)) +
          fderiv ℝ (plPhysTest Φ a s) (Z i)
            (rieszParticleField 2 Z i - vlasovField 2 f s (Z i))))
      (profileTimeInterval T) s := by
  have hsum : HasDerivWithinAt
      (fun t : ℝ => ∑ i : Fin N, plGT Φ a (t, (S (t - s) Z) i))
      (∑ i : Fin N,
        (bp_act f Φ s (a s) (Φ 0 s (Z i)) +
          fderiv ℝ (plPhysTest Φ a s) (Z i)
            (rieszParticleField 2 Z i - vlasovField 2 f s (Z i))))
      (profileTimeInterval T) s := by
    refine HasDerivWithinAt.fun_sum ?_
    intro i hi
    exact plGT_particle_deriv_eq hbase hframe ha hS hZ hs i
  have hscaled := hsum.const_mul ((N : ℝ) ^ (-(1 / 2 : ℝ)))
  have hEq : (fun t : ℝ => plFieldObs Φ a t (S (t - s) Z)) =
      fun t : ℝ => (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∑ i : Fin N, plGT Φ a (t, (S (t - s) Z) i) := by
    funext t
    exact plFieldObs_eq_sum Φ a t (S (t - s) Z)
  rw [hEq]
  exact hscaled

lemma plTransportDeriv_eq_factor {N : ℕ} {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {Z : Config N} (hZ : IsCollisionFree Z)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    plTransportDeriv T S Φ a s Z =
      (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin N,
        (bp_act f Φ s (a s) (Φ 0 s (Z i)) +
          fderiv ℝ (plPhysTest Φ a s) (Z i)
            (rieszParticleField 2 Z i - vlasovField 2 f s (Z i))) := by
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have h := plTransportDeriv_hasDerivWithinAt hbase hframe ha hS hZ hs
  exact h.derivWithin (pl_uniqueDiff_profile hbase.hT hsT)


/-- Velocity derivative of a phase test at a point, as a continuous linear map on
the velocity variable. -/
def plVelDeriv (b : Phase → ℝ) (z : Phase) : Pos →L[ℝ] ℝ :=
  (fderiv ℝ b z).comp (ContinuousLinearMap.inr ℝ Pos Pos)

lemma plVelDeriv_apply (b : Phase → ℝ) (z : Phase) (w : Pos) :
    plVelDeriv b z w = fderiv ℝ b z ((0 : Pos), w) := rfl

/-- Pair-field kernel in physical variables:
`d_v b_s(z) · (K(x - x') - E_s(x))`. -/
noncomputable def plPairH (f : ℝ → Phase → ℝ) (b : Phase → ℝ) (s : ℝ)
    (z z' : Phase) : ℝ :=
  plVelDeriv b z
    (rieszKernel 2 (position z - position z') - rieszField 2 f s (position z))

lemma pl_particleField_sub_vlasovField {N : ℕ} {f : ℝ → Phase → ℝ}
    (s : ℝ) (Z : Config N) (i : Fin N) :
    rieszParticleField 2 Z i - vlasovField 2 f s (Z i)
      = ((0 : Pos),
          rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i))) := by
  simp [rieszParticleField, vlasovField, configVelocity, velocity]

lemma pl_force_pair_decomposition {N : ℕ} {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hN : 0 < N) (Z : Config N) :
    let b : Phase → ℝ := plPhysTest Φ a s
    (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        (∑ i : Fin N, fderiv ℝ b (Z i)
          (rieszParticleField 2 Z i - vlasovField 2 f s (Z i)))
      = (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ)⁻¹ *
          (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            plPairH f b s (Z i) (Z j))
        - (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ)⁻¹ *
          (∑ i : Fin N, plVelDeriv b (Z i)
            (rieszField 2 f s (position (Z i)))) := by
  intro b
  set c : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) with hc
  set finv : ℝ := (N : ℝ)⁻¹ with hfinv
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  have hterm : ∀ i : Fin N,
      fderiv ℝ b (Z i)
          (rieszParticleField 2 Z i - vlasovField 2 f s (Z i))
        = finv * (∑ j ∈ Finset.univ.erase i,
            plPairH f b s (Z i) (Z j))
          - finv * plVelDeriv b (Z i)
              (rieszField 2 f s (position (Z i))) := by
    intro i
    rw [pl_particleField_sub_vlasovField]
    change plVelDeriv b (Z i)
        (rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i))) = _
    unfold rieszAcceleration
    rw [map_sub, map_smul]
    rw [show (∑ j ∈ Finset.univ.erase i,
        plPairH f b s (Z i) (Z j))
        = (∑ j ∈ Finset.univ.erase i,
            plVelDeriv b (Z i)
              (rieszKernel 2 (configPosition Z i - configPosition Z j)))
          - ((N : ℝ) - 1) *
            plVelDeriv b (Z i) (rieszField 2 f s (position (Z i))) by
      calc
        (∑ j ∈ Finset.univ.erase i, plPairH f b s (Z i) (Z j))
            = ∑ j ∈ Finset.univ.erase i,
                (plVelDeriv b (Z i)
                    (rieszKernel 2 (configPosition Z i - configPosition Z j))
                  - plVelDeriv b (Z i)
                    (rieszField 2 f s (position (Z i)))) := by
              apply Finset.sum_congr rfl
              intro j hj
              simp [plPairH, map_sub, configPosition]
        _ = (∑ j ∈ Finset.univ.erase i,
              plVelDeriv b (Z i)
                (rieszKernel 2 (configPosition Z i - configPosition Z j)))
            - ∑ j ∈ Finset.univ.erase i,
              plVelDeriv b (Z i) (rieszField 2 f s (position (Z i))) := by
              rw [Finset.sum_sub_distrib]
        _ = _ := by
              have hcard : (Finset.univ.erase i).card = N - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
                simp
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
              have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
                have h1 : (1 : ℕ) ≤ N := Nat.succ_le_of_lt hN
                rw [Nat.cast_sub h1]
                simp
              rw [hcast]]
    -- `plVelDeriv` commutes with the finite sum
    have hsum : plVelDeriv b (Z i)
        (∑ j ∈ Finset.univ.erase i,
          rieszKernel 2 (configPosition Z i - configPosition Z j))
        = ∑ j ∈ Finset.univ.erase i,
            plVelDeriv b (Z i)
              (rieszKernel 2 (configPosition Z i - configPosition Z j)) := by
      exact map_sum (plVelDeriv b (Z i)) _ _
    rw [hsum, hfinv]
    rw [mul_sub]
    have hinv : (N : ℝ)⁻¹ * ((N : ℝ) - 1) = 1 - (N : ℝ)⁻¹ := by
      field_simp [hpos]
    have htermE : (N : ℝ)⁻¹ * (((N : ℝ) - 1) *
        plVelDeriv b (Z i) (rieszField 2 f s (position (Z i))))
        = (1 - (N : ℝ)⁻¹) *
          plVelDeriv b (Z i) (rieszField 2 f s (position (Z i))) := by
      rw [← mul_assoc, hinv]
    rw [htermE]
    ring
  calc
    c * (∑ i : Fin N, fderiv ℝ b (Z i)
          (rieszParticleField 2 Z i - vlasovField 2 f s (Z i)))
        = c * (∑ i : Fin N,
            (finv * (∑ j ∈ Finset.univ.erase i, plPairH f b s (Z i) (Z j))
              - finv * plVelDeriv b (Z i)
                  (rieszField 2 f s (position (Z i))))) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          exact hterm i
    _ = c * ((∑ i : Fin N, finv *
            (∑ j ∈ Finset.univ.erase i, plPairH f b s (Z i) (Z j)))
          - (∑ i : Fin N, finv * plVelDeriv b (Z i)
              (rieszField 2 f s (position (Z i))))) := by
          congr 1
          rw [Finset.sum_sub_distrib]
    _ = c * finv * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            plPairH f b s (Z i) (Z j))
        - c * finv * (∑ i : Fin N, plVelDeriv b (Z i)
            (rieszField 2 f s (position (Z i)))) := by
          rw [mul_sub]
          congr 1
          · rw [← Finset.mul_sum]
            ring
          · rw [← Finset.mul_sum]
            ring

lemma pl_decay_value24 {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖f t z‖ ≤ C * japaneseBracket z ^ (-(24 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := h.rapid_decay_two 0 (by norm_num) 25
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := pr_jb_one_le z
  have hb : 0 < japaneseBracket z := by linarith
  have hk := hC t ht z
  rw [norm_iteratedFDeriv_zero] at hk
  have hD : 0 ≤ ‖f t z‖ := norm_nonneg _
  rw [show (-(24 : ℝ)) = -((24 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hb 24,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos hb 24)]
  have hmono : ‖f t z‖ * japaneseBracket z ^ 24 ≤
      ‖f t z‖ * japaneseBracket z ^ 25 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by norm_num)) hD
  nlinarith [hmono, hk]

lemma plPhysTest_bounds {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      (∀ z : Phase, |plPhysTest Φ a s z| ≤ A) ∧
      (∀ z : Phase, ‖fderiv ℝ (plPhysTest Φ a s) z‖ ≤ B) := by
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  obtain ⟨A, hA⟩ := ha.bounded
  have hAb := hA s hsT
  obtain ⟨M, hM0, hM⟩ := bp_flow_back_fderiv_bound hbase hframe
  refine ⟨A, A * M, hAb.1, mul_nonneg hAb.1 hM0, ?_, ?_⟩
  · intro z
    change |a s (Φ 0 s z)| ≤ A
    have h := hAb.2.2 (Φ 0 s z)
    have h0 : 0 ≤ ‖fderiv ℝ (a s) (Φ 0 s z)‖ := norm_nonneg _
    linarith
  · intro z
    have ha1 : ContDiff ℝ 1 (a s) := hAb.2.1
    have hΦ1 : ContDiff ℝ 1 (fun w : Phase => Φ 0 s w) := bp_flow_back_contDiff hframe hsT
    have hdiff_a : DifferentiableAt ℝ (a s) (Φ 0 s z) :=
      (ha1.differentiable one_ne_zero) _
    have hdiff_Φ : DifferentiableAt ℝ (fun w : Phase => Φ 0 s w) z :=
      (hΦ1.differentiable one_ne_zero) z
    have hcomp : HasFDerivAt (plPhysTest Φ a s)
        ((fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z)) z :=
      hdiff_a.hasFDerivAt.comp z hdiff_Φ.hasFDerivAt
    rw [show fderiv ℝ (plPhysTest Φ a s) z =
        (fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z) from
      hcomp.fderiv]
    calc ‖(fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z)‖
        ≤ ‖fderiv ℝ (a s) (Φ 0 s z)‖ * ‖fderiv ℝ (fun w : Phase => Φ 0 s w) z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ A * M := by
          have h1 : ‖fderiv ℝ (a s) (Φ 0 s z)‖ ≤ A := by
            have := hAb.2.2 (Φ 0 s z)
            have ha0 : 0 ≤ |a s (Φ 0 s z)| := abs_nonneg _
            linarith
          exact mul_le_mul h1 (hM s hsT z) (norm_nonneg _) hAb.1


lemma one_add_norm_sq_rpow_neg6_le (x : Pos) :
    (1 + ‖x‖ ^ 2) ^ (-(6 : ℝ)) ≤ 64 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hpos1 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hpos2 : 0 < 1 + ‖x‖ := by positivity
  have hpow : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have h4 : (1 + ‖x‖) ^ 4 ≤ 4 * (1 + ‖x‖ ^ 2) ^ 2 := by
    calc (1 + ‖x‖) ^ 4 = ((1 + ‖x‖) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (1 + ‖x‖ ^ 2)) ^ 2 := by gcongr
      _ = 4 * (1 + ‖x‖ ^ 2) ^ 2 := by ring
  have h6 : 4 * (1 + ‖x‖ ^ 2) ^ 2 ≤ 64 * (1 + ‖x‖ ^ 2) ^ 6 := by
    have h1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by nlinarith
    have hsq : (1 + ‖x‖ ^ 2) ^ 2 ≤ (1 + ‖x‖ ^ 2) ^ 6 := by
      have h4pow : (1 : ℝ) ≤ (1 + ‖x‖ ^ 2) ^ 4 := one_le_pow₀ h1
      calc (1 + ‖x‖ ^ 2) ^ 2 = (1 + ‖x‖ ^ 2) ^ 2 * 1 := by ring
        _ ≤ (1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖x‖ ^ 2) ^ 4 :=
            mul_le_mul_of_nonneg_left h4pow (by positivity)
        _ = (1 + ‖x‖ ^ 2) ^ 6 := by ring
    nlinarith
  have hnat : (1 + ‖x‖) ^ 4 ≤ 64 * (1 + ‖x‖ ^ 2) ^ 6 := h4.trans h6
  rw [show (-(6 : ℝ)) = -((6 : ℕ) : ℝ) by norm_num,
    show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hpos1.le, Real.rpow_neg hpos2.le,
    Real.rpow_natCast, Real.rpow_natCast]
  have hinv := inv_anti₀ (by positivity : 0 < (1 + ‖x‖) ^ 4) hnat
  -- hinv : (64 * A)⁻¹ ≤ B⁻¹
  calc ((1 + ‖x‖ ^ 2) ^ 6)⁻¹
      = 64 * ((64 : ℝ) * (1 + ‖x‖ ^ 2) ^ 6)⁻¹ := by
        field_simp [hpos1.ne']
    _ ≤ 64 * ((1 + ‖x‖) ^ 4)⁻¹ := by
        gcongr


/-- The force field at fixed spatial source `w`:
`K(x - w) - E_s(x)`. -/
noncomputable def plForcePos (f : ℝ → Phase → ℝ) (s : ℝ) (w x : Pos) : Pos :=
  rieszKernel 2 (x - w) - rieszField 2 f s x

lemma pl_integrable_force_component_mul_decay {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (w : Pos) {g : Phase → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hgcont : Continuous g)
    (hgdecay : ∀ y : Phase, ‖g y‖ ≤ C * japaneseBracket y ^ (-(24 : ℝ)))
    (k : Fin 3) :
    Integrable (fun y : Phase => (plForcePos f s w (position y)) k * g y)
      (volume : Measure Phase) := by
  set A : Pos → ℝ := fun x => ‖plForcePos f s w x‖ * (1 + ‖x‖) ^ (-(4 : ℝ)) with hAdef
  set Bv : Pos → ℝ := fun v => (1 + ‖v‖ ^ 2) ^ (-(6 : ℝ)) with hBdef
  have hA : Integrable A (volume : Measure Pos) := by
    simpa [A, plForcePos] using pl_force_weight_integrable hbase hs w
  have hBv : Integrable Bv (volume : Measure Pos) := by
    simpa [Bv] using (integrable_one_add_norm_sq_rpow_neg (p := 6) (by norm_num))
  have hprod : Integrable (fun p : Pos × Pos => (C * 64) * (A p.1 * Bv p.2))
      (volume.prod volume) := by
    have := (hA.mul_prod hBv).const_mul (C * 64)
    simpa [mul_assoc] using this
  have hprod' : Integrable (fun p : Pos × Pos => (C * 64) * (A p.1 * Bv p.2))
      (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod Pos Pos]
    exact hprod
  have hmeas : AEStronglyMeasurable
      (fun y : Phase => (plForcePos f s w (position y)) k * g y)
      (volume : Measure Phase) := by
    have hKmeas : Measurable (fun y : Phase => rieszKernel 2 (position y - w)) :=
      (pr_rieszKernel_measurable 2).comp
        ((measurable_fst : Measurable fun y : Phase => y.1).sub measurable_const)
    have hEmeas : Measurable (fun y : Phase => rieszField 2 f s (position y)) :=
      (pl_field_measurable hbase hs).comp
        (measurable_fst : Measurable fun y : Phase => y.1)
    have hFmeas : Measurable (fun y : Phase => plForcePos f s w (position y)) := by
      have h := hKmeas.sub hEmeas
      convert h using 1
      funext y
      simp [plForcePos]
    have hcoordcont : Continuous (fun z : Pos => z.ofLp k) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k
    have hcoord : Measurable (fun y : Phase => (plForcePos f s w (position y)) k) :=
      hcoordcont.measurable.comp hFmeas
    exact (hcoord.mul hgcont.measurable).aestronglyMeasurable
  refine hprod'.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
  have hcoord : |(plForcePos f s w (position y)) k| ≤
      ‖plForcePos f s w (position y)‖ := by
    simpa using (PiLp.norm_apply_le (p := 2) (plForcePos f s w (position y)) k)
  have hgabs : |g y| ≤ C * japaneseBracket y ^ (-(24 : ℝ)) := by
    simpa [Real.norm_eq_abs] using hgdecay y
  calc ‖(plForcePos f s w (position y)) k * g y‖
      = |(plForcePos f s w (position y)) k| * |g y| := by
        rw [Real.norm_eq_abs, abs_mul]
    _ ≤ ‖plForcePos f s w (position y)‖ * (C * japaneseBracket y ^ (-(24 : ℝ))) := by
        exact mul_le_mul hcoord hgabs (abs_nonneg _) (norm_nonneg _)
    _ ≤ ‖plForcePos f s w (position y)‖ *
          (C * ((1 + ‖position y‖ ^ 2) ^ (-(6 : ℝ)) *
            (1 + ‖velocity y‖ ^ 2) ^ (-(6 : ℝ)))) := by
        gcongr
        exact bp_jb_neg24_le_prod (position y) (velocity y)
    _ = C * (‖plForcePos f s w (position y)‖ *
          ((1 + ‖position y‖ ^ 2) ^ (-(6 : ℝ)) *
            (1 + ‖velocity y‖ ^ 2) ^ (-(6 : ℝ)))) := by ring
    _ ≤ C * (‖plForcePos f s w (position y)‖ *
          (64 * (1 + ‖position y‖) ^ (-(4 : ℝ)) *
            (1 + ‖velocity y‖ ^ 2) ^ (-(6 : ℝ)))) := by
        have hWv0 : 0 ≤ (1 + ‖velocity y‖ ^ 2) ^ (-(6 : ℝ)) :=
          Real.rpow_nonneg (by positivity) _
        have hw := one_add_norm_sq_rpow_neg6_le (position y)
        have hmul := mul_le_mul_of_nonneg_left hw hWv0
        have hmul' : (1 + ‖position y‖ ^ 2) ^ (-(6 : ℝ)) *
              (1 + ‖velocity y‖ ^ 2) ^ (-(6 : ℝ)) ≤
            (64 * (1 + ‖position y‖) ^ (-(4 : ℝ))) *
              (1 + ‖velocity y‖ ^ 2) ^ (-(6 : ℝ)) := by
          calc (1 + ‖position y‖ ^ 2) ^ (-(6 : ℝ)) *
                (1 + ‖velocity y‖ ^ 2) ^ (-(6 : ℝ))
              = (1 + ‖velocity y‖ ^ 2) ^ (-(6 : ℝ)) *
                (1 + ‖position y‖ ^ 2) ^ (-(6 : ℝ)) := by rw [mul_comm]
            _ ≤ (1 + ‖velocity y‖ ^ 2) ^ (-(6 : ℝ)) *
                (64 * (1 + ‖position y‖) ^ (-(4 : ℝ))) := hmul
            _ = _ := by ring
        have hforce0 : 0 ≤ ‖plForcePos f s w (position y)‖ := norm_nonneg _
        have hinner : ‖plForcePos f s w (position y)‖ *
              ((1 + ‖position y‖ ^ 2) ^ (-(6 : ℝ)) *
                (1 + ‖velocity y‖ ^ 2) ^ (-(6 : ℝ))) ≤
            ‖plForcePos f s w (position y)‖ *
              ((64 * (1 + ‖position y‖) ^ (-(4 : ℝ))) *
                (1 + ‖velocity y‖ ^ 2) ^ (-(6 : ℝ))) :=
          mul_le_mul_of_nonneg_left hmul' hforce0
        exact mul_le_mul_of_nonneg_left hinner hC0
    _ = (C * 64) * (A (position y) * Bv (velocity y)) := by
        simp [A, Bv]
        ring

lemma pl_bp_act_eq_force_integral {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z : Phase) :
    bp_act f Φ s (a s) (Φ 0 s z)
      = ∫ y : Phase, plVelDeriv (f s) y
          (plForcePos f s (position z) (position y)) *
          plPhysTest Φ a s y ∂(volume : Measure Phase) := by
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  have hinv : Φ s 0 (Φ 0 s z) = z := hframe.characteristics.inverse hsT h0 z
  have h1 := bp_kernelAct_eq_phys hbase hframe hsT (a s) (Φ 0 s z)
  calc
    bp_act f Φ s (a s) (Φ 0 s z)
        = ∫ y : Phase, f s y *
            (linearisedKernel 2 f s y (Φ s 0 (Φ 0 s z)) * a s (Φ 0 s y))
            ∂(volume : Measure Phase) := h1
    _ = ∫ y : Phase, f s y *
            (linearisedKernel 2 f s y z * a s (Φ 0 s y))
            ∂(volume : Measure Phase) := by
          congr 1
          funext y
          rw [hinv]
    _ = ∫ y : Phase, plVelDeriv (f s) y
          (plForcePos f s (position z) (position y)) *
          plPhysTest Φ a s y ∂(volume : Measure Phase) := by
          congr 1
          funext y
          have hscore := bp_linearisedKernel_eq hbase hsT y z
          have hf : f s y * linearisedKernel 2 f s y z =
              ⟪bp_Vf f s y,
                rieszKernel 2 (position y - position z) -
                  rieszField 2 f s (position y)⟫_ℝ := by
            simpa [linearisedForceKernel] using hscore
          calc f s y * (linearisedKernel 2 f s y z * a s (Φ 0 s y))
              = (f s y * linearisedKernel 2 f s y z) * a s (Φ 0 s y) := by ring
            _ = ⟪bp_Vf f s y,
                  rieszKernel 2 (position y - position z) -
                    rieszField 2 f s (position y)⟫_ℝ * a s (Φ 0 s y) := by rw [hf]
            _ = plVelDeriv (f s) y (plForcePos f s (position z) (position y)) *
                  plPhysTest Φ a s y := by
                simp [plVelDeriv, plForcePos, plPhysTest, bp_Vf_inner,
                  linearisedForceKernel]


/-- Velocity coordinate direction `(0, e_k)` in phase space. -/
def plVelDir (k : Fin 3) : Phase :=
  ((0 : Pos), (EuclideanSpace.single k (1 : ℝ) : Pos))

lemma plVelDir_norm_le_one (k : Fin 3) : ‖plVelDir k‖ ≤ 1 := by
  simp [plVelDir, Prod.norm_def]


lemma pl_coord_ibp_data {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z : Phase) (k : Fin 3) :
    Integrable (fun y : Phase => (plForcePos f s (position z) (position y)) k *
        (f s y * fderiv ℝ (plPhysTest Φ a s) y (plVelDir k)))
        (volume : Measure Phase) ∧
    Integrable (fun y : Phase => (plForcePos f s (position z) (position y)) k *
        (fderiv ℝ (f s) y (plVelDir k) * plPhysTest Φ a s y))
        (volume : Measure Phase) ∧
    (∫ y : Phase, (plForcePos f s (position z) (position y)) k *
        fderiv ℝ (fun y : Phase => f s y * plPhysTest Φ a s y) y (plVelDir k)
        ∂(volume : Measure Phase)) = 0 := by
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  obtain ⟨Cf, hCf0, hCf⟩ := pl_decay_value24 hbase
  obtain ⟨Cdf, hCdf0, hCdf⟩ := bp_decay_fderiv_24 hbase
  obtain ⟨A, B, hA0, hB0, hAb, hBb⟩ := plPhysTest_bounds hbase hframe ha hs
  have hCft : ∀ y : Phase, ‖f s y‖ ≤ Cf * japaneseBracket y ^ (-(24 : ℝ)) :=
    fun y => hCf s hsT y
  have hCdft : ∀ y : Phase, ‖fderiv ℝ (f s) y‖ ≤ Cdf * japaneseBracket y ^ (-(24 : ℝ)) :=
    fun y => hCdf s hsT y
  have hfs_cont : Continuous (f s) := (hbase.contDiff_two s hsT).continuous
  have hfs_diff : Differentiable ℝ (f s) :=
    (hbase.contDiff_two s hsT).differentiable (by norm_num)
  have hfs_fderiv_cont : Continuous (fderiv ℝ (f s)) :=
    (hbase.contDiff_two s hsT).continuous_fderiv (by norm_num)
  have hb_cont : Continuous (plPhysTest Φ a s) :=
    (plPhysTest_contDiff hframe ha hsT).continuous
  have hb_diff : Differentiable ℝ (plPhysTest Φ a s) :=
    (plPhysTest_contDiff hframe ha hsT).differentiable one_ne_zero
  have hb_fderiv_cont : Continuous (fderiv ℝ (plPhysTest Φ a s)) :=
    (plPhysTest_contDiff hframe ha hsT).continuous_fderiv one_ne_zero
  have hdir_le : ‖plVelDir k‖ ≤ 1 := plVelDir_norm_le_one k
  -- the three integrable test functions
  let F : Phase → ℝ := fun y => f s y * plPhysTest Φ a s y
  let g2 : Phase → ℝ := fun y => f s y * fderiv ℝ (plPhysTest Φ a s) y (plVelDir k)
  let g3 : Phase → ℝ := fun y => fderiv ℝ (f s) y (plVelDir k) * plPhysTest Φ a s y
  have hF_cont : Continuous F := hfs_cont.mul hb_cont
  have hF_decay : ∀ y : Phase, ‖F y‖ ≤ (Cf * A) * japaneseBracket y ^ (-(24 : ℝ)) := by
    intro y
    have h1 : |plPhysTest Φ a s y| ≤ A := by simpa [Real.norm_eq_abs] using hAb y
    have h2 : |f s y| ≤ Cf * japaneseBracket y ^ (-(24 : ℝ)) := by
      simpa [Real.norm_eq_abs] using hCft y
    have h3 : 0 ≤ japaneseBracket y ^ (-(24 : ℝ)) :=
      Real.rpow_nonneg (japaneseBracket_pos y).le _
    simp only [F, Real.norm_eq_abs, abs_mul]
    calc |f s y| * |plPhysTest Φ a s y|
        ≤ (Cf * japaneseBracket y ^ (-(24 : ℝ))) * A :=
          mul_le_mul h2 h1 (abs_nonneg _) (mul_nonneg hCf0 h3)
      _ = (Cf * A) * japaneseBracket y ^ (-(24 : ℝ)) := by ring
  have h2_cont : Continuous g2 := by
    have hd : Continuous (fun y : Phase => fderiv ℝ (plPhysTest Φ a s) y (plVelDir k)) :=
      hb_fderiv_cont.clm_apply continuous_const
    exact hfs_cont.mul hd
  have h2_decay : ∀ y : Phase, ‖g2 y‖ ≤ (Cf * B) * japaneseBracket y ^ (-(24 : ℝ)) := by
    intro y
    have h1 : |f s y| ≤ Cf * japaneseBracket y ^ (-(24 : ℝ)) := by
      simpa [Real.norm_eq_abs] using hCft y
    have hd : |fderiv ℝ (plPhysTest Φ a s) y (plVelDir k)| ≤ B := by
      have hnorm : ‖fderiv ℝ (plPhysTest Φ a s) y (plVelDir k)‖ ≤ B := by
        calc ‖fderiv ℝ (plPhysTest Φ a s) y (plVelDir k)‖
            ≤ ‖fderiv ℝ (plPhysTest Φ a s) y‖ * ‖plVelDir k‖ :=
              (fderiv ℝ (plPhysTest Φ a s) y).le_opNorm _
          _ ≤ B * 1 := by
              exact mul_le_mul (hBb y) hdir_le (norm_nonneg _) hB0
          _ = B := mul_one _
      simpa [Real.norm_eq_abs] using hnorm
    have h3 : 0 ≤ japaneseBracket y ^ (-(24 : ℝ)) :=
      Real.rpow_nonneg (japaneseBracket_pos y).le _
    simp only [g2, Real.norm_eq_abs, abs_mul]
    calc |f s y| * |fderiv ℝ (plPhysTest Φ a s) y (plVelDir k)|
        ≤ (Cf * japaneseBracket y ^ (-(24 : ℝ))) * B :=
          mul_le_mul h1 hd (abs_nonneg _) (mul_nonneg hCf0 h3)
      _ = (Cf * B) * japaneseBracket y ^ (-(24 : ℝ)) := by ring
  have h3_cont : Continuous g3 := by
    have hd : Continuous (fun y : Phase => fderiv ℝ (f s) y (plVelDir k)) :=
      hfs_fderiv_cont.clm_apply continuous_const
    exact hd.mul hb_cont
  have h3_decay : ∀ y : Phase, ‖g3 y‖ ≤ (Cdf * A) * japaneseBracket y ^ (-(24 : ℝ)) := by
    intro y
    have hd : |fderiv ℝ (f s) y (plVelDir k)| ≤ Cdf * japaneseBracket y ^ (-(24 : ℝ)) := by
      have hnorm : ‖fderiv ℝ (f s) y (plVelDir k)‖ ≤
          Cdf * japaneseBracket y ^ (-(24 : ℝ)) := by
        calc ‖fderiv ℝ (f s) y (plVelDir k)‖
            ≤ ‖fderiv ℝ (f s) y‖ * ‖plVelDir k‖ :=
              (fderiv ℝ (f s) y).le_opNorm _
          _ ≤ (Cdf * japaneseBracket y ^ (-(24 : ℝ))) * 1 := by
              exact mul_le_mul (hCdft y) hdir_le (norm_nonneg _)
                (mul_nonneg hCdf0 (Real.rpow_nonneg (japaneseBracket_pos y).le _))
          _ = Cdf * japaneseBracket y ^ (-(24 : ℝ)) := mul_one _
      simpa [Real.norm_eq_abs] using hnorm
    have h1 : |plPhysTest Φ a s y| ≤ A := by simpa [Real.norm_eq_abs] using hAb y
    have h3 : 0 ≤ japaneseBracket y ^ (-(24 : ℝ)) :=
      Real.rpow_nonneg (japaneseBracket_pos y).le _
    simp only [g3, Real.norm_eq_abs, abs_mul]
    calc |fderiv ℝ (f s) y (plVelDir k)| * |plPhysTest Φ a s y|
        ≤ (Cdf * japaneseBracket y ^ (-(24 : ℝ))) * A :=
          mul_le_mul hd h1 (abs_nonneg _) (mul_nonneg hCdf0 h3)
      _ = (Cdf * A) * japaneseBracket y ^ (-(24 : ℝ)) := by ring
  -- integrability of c * F
  have hint1 : Integrable (fun y : Phase =>
      (plForcePos f s (position z) (position y)) k * F y) (volume : Measure Phase) :=
    pl_integrable_force_component_mul_decay hbase hsT (position z)
      (mul_nonneg hCf0 hA0) hF_cont hF_decay k
  -- derivative of F along the velocity coordinate
  have hderiv : ∀ y : Phase,
      fderiv ℝ F y (plVelDir k) = g3 y + g2 y := by
    intro y
    change fderiv ℝ (f s * plPhysTest Φ a s) y (plVelDir k) =
      fderiv ℝ (f s) y (plVelDir k) * plPhysTest Φ a s y +
        f s y * fderiv ℝ (plPhysTest Φ a s) y (plVelDir k)
    rw [fderiv_mul (hfs_diff y) (hb_diff y)]
    simp [smul_eq_mul, mul_comm, add_comm]
  have hint2a : Integrable (fun y : Phase =>
      (plForcePos f s (position z) (position y)) k * g3 y) (volume : Measure Phase) :=
    pl_integrable_force_component_mul_decay hbase hsT (position z)
      (mul_nonneg hCdf0 hA0) h3_cont h3_decay k
  have hint2b : Integrable (fun y : Phase =>
      (plForcePos f s (position z) (position y)) k * g2 y) (volume : Measure Phase) :=
    pl_integrable_force_component_mul_decay hbase hsT (position z)
      (mul_nonneg hCf0 hB0) h2_cont h2_decay k
  have hint2 : Integrable (fun y : Phase =>
      (plForcePos f s (position z) (position y)) k * fderiv ℝ F y (plVelDir k))
      (volume : Measure Phase) := by
    have hsum := hint2a.add hint2b
    refine hsum.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply]
    rw [hderiv y]
    ring
  have hFdiff : Differentiable ℝ F := hfs_diff.mul hb_diff
  have hc : ∀ (y : Phase) (t : ℝ),
      (fun y : Phase => (plForcePos f s (position z) (position y)) k)
        (y + t • plVelDir k) =
      (fun y : Phase => (plForcePos f s (position z) (position y)) k) y := by
    intro y t
    simp [plVelDir, plForcePos, position]
  refine ⟨?_, ?_, ?_⟩
  · simpa [g2] using hint2b
  · simpa [g3] using hint2a
  · exact pr_integral_coeff_lineDeriv hFdiff hc hint1 hint2


lemma pl_coord_ibp_eq {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z : Phase) (k : Fin 3) :
    (∫ y : Phase, (plForcePos f s (position z) (position y)) k *
        (f s y * fderiv ℝ (plPhysTest Φ a s) y (plVelDir k))
        ∂(volume : Measure Phase))
      = - (∫ y : Phase, (plForcePos f s (position z) (position y)) k *
          (fderiv ℝ (f s) y (plVelDir k) * plPhysTest Φ a s y)
          ∂(volume : Measure Phase)) := by
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  obtain ⟨hI2, hI3, hzero⟩ := pl_coord_ibp_data hbase hframe ha hs z k
  have hfs_diff : Differentiable ℝ (f s) :=
    (hbase.contDiff_two s hsT).differentiable (by norm_num)
  have hb_diff : Differentiable ℝ (plPhysTest Φ a s) :=
    (plPhysTest_contDiff hframe ha hsT).differentiable one_ne_zero
  let c : Phase → ℝ := fun y => (plForcePos f s (position z) (position y)) k
  let g2 : Phase → ℝ := fun y => f s y * fderiv ℝ (plPhysTest Φ a s) y (plVelDir k)
  let g3 : Phase → ℝ := fun y => fderiv ℝ (f s) y (plVelDir k) * plPhysTest Φ a s y
  have hpt : ∀ y : Phase,
      c y * fderiv ℝ (fun y : Phase => f s y * plPhysTest Φ a s y) y (plVelDir k)
        = c y * g3 y + c y * g2 y := by
    intro y
    have hderiv : fderiv ℝ (fun y : Phase => f s y * plPhysTest Φ a s y) y (plVelDir k)
        = g3 y + g2 y := by
      change fderiv ℝ (f s * plPhysTest Φ a s) y (plVelDir k) =
        fderiv ℝ (f s) y (plVelDir k) * plPhysTest Φ a s y +
          f s y * fderiv ℝ (plPhysTest Φ a s) y (plVelDir k)
      rw [fderiv_mul (hfs_diff y) (hb_diff y)]
      simp [smul_eq_mul, mul_comm, add_comm]
    rw [hderiv]
    ring
  have hzero' : (∫ y : Phase, (c y * g3 y + c y * g2 y)
      ∂(volume : Measure Phase)) = 0 := by
    rw [← hzero]
    congr 1
    funext y
    exact (hpt y).symm
  have hsplit : (∫ y : Phase, (c y * g3 y + c y * g2 y)
      ∂(volume : Measure Phase))
      = (∫ y : Phase, c y * g3 y ∂(volume : Measure Phase)) +
        (∫ y : Phase, c y * g2 y ∂(volume : Measure Phase)) :=
    integral_add hI3 hI2
  have hsum : (∫ y : Phase, c y * g3 y ∂(volume : Measure Phase)) +
      (∫ y : Phase, c y * g2 y ∂(volume : Measure Phase)) = 0 := by
    rw [← hsplit]
    exact hzero'
  have hgoal : (∫ y : Phase, c y * g2 y ∂(volume : Measure Phase))
      = - (∫ y : Phase, c y * g3 y ∂(volume : Measure Phase)) := by
    linarith
  simpa [c, g2, g3] using hgoal

lemma pl_h2_eq_neg_bp_act {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z : Phase) :
    (∫ y : Phase, f s y * plVelDeriv (plPhysTest Φ a s) y
        (plForcePos f s (position z) (position y)) ∂(volume : Measure Phase))
      = - bp_act f Φ s (a s) (Φ 0 s z) := by
  let b : Phase → ℝ := plPhysTest Φ a s
  let force : Phase → Pos := fun y => plForcePos f s (position z) (position y)
  have hpt : ∀ y : Phase,
      f s y * plVelDeriv b y (force y)
        = ∑ k : Fin 3, (force y) k * (f s y * fderiv ℝ b y (plVelDir k)) := by
    intro y
    change f s y * fderiv ℝ b y (0, force y) = _
    rw [pr_clm_snd_sum (fderiv ℝ b y) (force y)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp [plVelDir]
    ring
  have hI2k : ∀ k : Fin 3, Integrable (fun y : Phase =>
      (plForcePos f s (position z) (position y)) k *
        (f s y * fderiv ℝ (plPhysTest Φ a s) y (plVelDir k)))
      (volume : Measure Phase) :=
    fun k => (pl_coord_ibp_data hbase hframe ha hs z k).1
  have hI3k : ∀ k : Fin 3, Integrable (fun y : Phase =>
      (plForcePos f s (position z) (position y)) k *
        (fderiv ℝ (f s) y (plVelDir k) * plPhysTest Φ a s y))
      (volume : Measure Phase) :=
    fun k => (pl_coord_ibp_data hbase hframe ha hs z k).2.1
  have hstep1 : (∫ y : Phase, f s y * plVelDeriv b y (force y)
        ∂(volume : Measure Phase))
      = ∑ k : Fin 3, ∫ y : Phase,
          (plForcePos f s (position z) (position y)) k *
            (f s y * fderiv ℝ b y (plVelDir k))
          ∂(volume : Measure Phase) := by
    calc
      (∫ y : Phase, f s y * plVelDeriv b y (force y)
          ∂(volume : Measure Phase))
          = ∫ y : Phase, ∑ k : Fin 3,
              (force y) k * (f s y * fderiv ℝ b y (plVelDir k))
              ∂(volume : Measure Phase) := by
              congr 1
              funext y
              exact hpt y
      _ = ∑ k : Fin 3, ∫ y : Phase,
              (force y) k * (f s y * fderiv ℝ b y (plVelDir k))
              ∂(volume : Measure Phase) := by
              rw [integral_finsetSum]
              intro k hk
              simpa [force, b] using hI2k k
  have hstep2 : (∑ k : Fin 3, ∫ y : Phase,
        (plForcePos f s (position z) (position y)) k *
          (f s y * fderiv ℝ b y (plVelDir k))
        ∂(volume : Measure Phase))
      = - ∑ k : Fin 3, ∫ y : Phase,
          (plForcePos f s (position z) (position y)) k *
            (fderiv ℝ (f s) y (plVelDir k) * plPhysTest Φ a s y)
          ∂(volume : Measure Phase) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simpa [b] using pl_coord_ibp_eq hbase hframe ha hs z k
  have hReassemble : (∑ k : Fin 3, ∫ y : Phase,
        (plForcePos f s (position z) (position y)) k *
          (fderiv ℝ (f s) y (plVelDir k) * plPhysTest Φ a s y)
        ∂(volume : Measure Phase))
      = ∫ y : Phase, plVelDeriv (f s) y (force y) * b y
        ∂(volume : Measure Phase) := by
    rw [← integral_finsetSum]
    · congr 1
      funext y
      have hsum_eq : (∑ k : Fin 3,
          (force y) k * (fderiv ℝ (f s) y (plVelDir k) * b y))
          = (∑ k : Fin 3, (force y) k * fderiv ℝ (f s) y (plVelDir k)) * b y := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      rw [hsum_eq]
      have hclm := pr_clm_snd_sum (fderiv ℝ (f s) y) (force y)
      have hcoef : (∑ k : Fin 3, (force y) k * fderiv ℝ (f s) y (plVelDir k))
          = fderiv ℝ (f s) y (0, force y) := by
        rw [hclm]
        apply Finset.sum_congr rfl
        intro k hk
        simp [plVelDir]
      rw [hcoef]
      change fderiv ℝ (f s) y (0, force y) * b y =
        fderiv ℝ (f s) y (0, force y) * b y
      rfl
    · intro k hk
      simpa [force, b] using hI3k k
  have hfinal : (∫ y : Phase, plVelDeriv (f s) y (force y) * b y
      ∂(volume : Measure Phase))
      = ∫ y : Phase, plVelDeriv (f s) y
          (plForcePos f s (position z) (position y)) *
          plPhysTest Φ a s y ∂(volume : Measure Phase) := by
    rfl
  calc
    (∫ y : Phase, f s y * plVelDeriv (plPhysTest Φ a s) y
        (plForcePos f s (position z) (position y)) ∂(volume : Measure Phase))
        = - ∑ k : Fin 3, ∫ y : Phase,
            (plForcePos f s (position z) (position y)) k *
              (fderiv ℝ (f s) y (plVelDir k) * plPhysTest Φ a s y)
            ∂(volume : Measure Phase) := by
            change (∫ y : Phase, f s y * plVelDeriv b y (force y)
              ∂(volume : Measure Phase)) = _
            rw [hstep1, hstep2]
    _ = - (∫ y : Phase, plVelDeriv (f s) y (force y) * b y
            ∂(volume : Measure Phase)) := by rw [hReassemble]
    _ = - bp_act f Φ s (a s) (Φ 0 s z) := by
            rw [pl_bp_act_eq_force_integral hbase hframe ha hs z]


lemma pl_pairH_first_marginal_zero {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z : Phase) :
    (∫ z' : Phase, plPairH f (plPhysTest Φ a s) s z z'
        ∂(vlasovMeasure f s)) = 0 := by
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  let b : Phase → ℝ := plPhysTest Φ a s
  let xz : Pos := position z
  let Ez : Pos := rieszField 2 f s xz
  let force : Phase → Pos := fun z' =>
    rieszKernel 2 (xz - position z') - Ez
  have hforce_int : Integrable force (vlasovMeasure f s) := by
    simpa [force, xz, Ez, position] using pl_force_integrable hbase hsT xz
  have hK_vol : Integrable (fun z' : Phase =>
      f s z' • rieszKernel 2 (xz - position z')) (volume : Measure Phase) := by
    simpa [xz, position] using pl_riesz_integrable hbase hsT xz
  have hE_vol : Integrable (fun z' : Phase => f s z' • Ez)
      (volume : Measure Phase) :=
    (hbase.classical.integrable s hsT).smul_const Ez
  have hforce_zero : (∫ z' : Phase, force z' ∂(vlasovMeasure f s)) = 0 := by
    rw [pl_vlasov_integral hbase hsT force]
    have hsplit : (∫ z' : Phase, f s z' • force z')
        = (∫ z' : Phase, f s z' • rieszKernel 2 (xz - position z'))
          - (∫ z' : Phase, f s z' • Ez) := by
      have e : (fun z' : Phase => f s z' • force z')
          = fun z' : Phase => f s z' • rieszKernel 2 (xz - position z') -
              f s z' • Ez := by
        funext z'
        simp [force, smul_sub]
      rw [e, integral_sub hK_vol hE_vol]
    rw [hsplit]
    have hK : (∫ z' : Phase, f s z' • rieszKernel 2 (xz - position z')) = Ez := by
      simpa [xz, Ez, position] using pl_riesz_fubini hbase hsT xz
    have hE : (∫ z' : Phase, f s z' • Ez) = Ez := by
      rw [integral_smul_const, pathLoss_integral_one_proof hbase hsT, one_smul]
    rw [hK, hE]
    exact sub_self Ez
  calc
    (∫ z' : Phase, plPairH f (plPhysTest Φ a s) s z z'
        ∂(vlasovMeasure f s))
        = ∫ z' : Phase, plVelDeriv b z (force z') ∂(vlasovMeasure f s) := by
          simp [plPairH, b, force, xz, Ez]
    _ = plVelDeriv b z (∫ z' : Phase, force z' ∂(vlasovMeasure f s)) :=
          (plVelDeriv b z).integral_comp_comm hforce_int
    _ = 0 := by rw [hforce_zero, map_zero]


lemma pl_pairH_second_marginal_eq {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z : Phase) :
    (∫ y : Phase, plPairH f (plPhysTest Φ a s) s y z
        ∂(vlasovMeasure f s))
      = - bp_act f Φ s (a s) (Φ 0 s z) := by
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  rw [pl_vlasov_integral hbase hsT (fun y : Phase =>
    plPairH f (plPhysTest Φ a s) s y z)]
  have e : (fun y : Phase => f s y • plPairH f (plPhysTest Φ a s) s y z)
      = fun y : Phase => f s y * plVelDeriv (plPhysTest Φ a s) y
          (plForcePos f s (position z) (position y)) := by
    funext y
    simp [plPairH, plForcePos, smul_eq_mul, mul_comm]
  rw [e]
  exact pl_h2_eq_neg_bp_act hbase hframe ha hs z


lemma pl_rpow_neg_half_mul_inv {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ)⁻¹ = (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hexp : (-(3 / 2 : ℝ)) = -(1 / 2 : ℝ) + (-1 : ℝ) := by ring
  rw [hexp, Real.rpow_add hpos]
  congr 1
  rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hpos.le, Real.rpow_natCast, pow_one]


lemma plTransportDeriv_eq_pair_marginal {N : ℕ} {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {Z : Config N} (hZ : IsCollisionFree Z)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hN : 0 < N) :
    let b : Phase → ℝ := plPhysTest Φ a s
    plTransportDeriv T S Φ a s Z
      = (N : ℝ) ^ (-(3 / 2 : ℝ)) *
          ((∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              plPairH f b s (Z i) (Z j))
            - (N : ℝ) * (∑ i : Fin N,
                ∫ y : Phase, plPairH f b s y (Z i) ∂(vlasovMeasure f s))
            - (∑ i : Fin N, plVelDeriv b (Z i)
                (rieszField 2 f s (position (Z i))))) := by
  intro b
  set c : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) with hc
  set finv : ℝ := (N : ℝ)⁻¹ with hfinv
  have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hpos
  have hderiv := plTransportDeriv_eq_factor hbase hframe ha hS hZ hs
  have hforce_sub : ∀ i : Fin N,
      fderiv ℝ b (Z i) (rieszParticleField 2 Z i - vlasovField 2 f s (Z i))
        = plVelDeriv b (Z i)
            (rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i))) := by
    intro i
    rw [pl_particleField_sub_vlasovField]
    rfl
  have hc_sum : c * (∑ i : Fin N,
      (bp_act f Φ s (a s) (Φ 0 s (Z i)) +
        fderiv ℝ b (Z i) (rieszParticleField 2 Z i - vlasovField 2 f s (Z i))))
      = c * (∑ i : Fin N, bp_act f Φ s (a s) (Φ 0 s (Z i))) +
        c * (∑ i : Fin N, fderiv ℝ b (Z i)
          (rieszParticleField 2 Z i - vlasovField 2 f s (Z i))) := by
    calc
      c * (∑ i : Fin N,
          (bp_act f Φ s (a s) (Φ 0 s (Z i)) +
            fderiv ℝ b (Z i) (rieszParticleField 2 Z i - vlasovField 2 f s (Z i))))
          = ∑ i : Fin N, c *
              (bp_act f Φ s (a s) (Φ 0 s (Z i)) +
                fderiv ℝ b (Z i) (rieszParticleField 2 Z i - vlasovField 2 f s (Z i))) := by
              rw [Finset.mul_sum]
      _ = ∑ i : Fin N,
              (c * bp_act f Φ s (a s) (Φ 0 s (Z i)) +
                c * fderiv ℝ b (Z i)
                  (rieszParticleField 2 Z i - vlasovField 2 f s (Z i))) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i : Fin N, c * bp_act f Φ s (a s) (Φ 0 s (Z i))) +
            (∑ i : Fin N, c * fderiv ℝ b (Z i)
              (rieszParticleField 2 Z i - vlasovField 2 f s (Z i))) :=
              Finset.sum_add_distrib
      _ = c * (∑ i : Fin N, bp_act f Φ s (a s) (Φ 0 s (Z i))) +
            c * (∑ i : Fin N, fderiv ℝ b (Z i)
              (rieszParticleField 2 Z i - vlasovField 2 f s (Z i))) := by
              rw [Finset.mul_sum, Finset.mul_sum]
  have hA_sum : (∑ i : Fin N, bp_act f Φ s (a s) (Φ 0 s (Z i)))
      = - (∑ i : Fin N,
          ∫ y : Phase, plPairH f b s y (Z i) ∂(vlasovMeasure f s)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h2i := pl_pairH_second_marginal_eq hbase hframe ha hs (Z i)
    change bp_act f Φ s (a s) (Φ 0 s (Z i))
      = - ∫ y : Phase, plPairH f (plPhysTest Φ a s) s y (Z i)
          ∂(vlasovMeasure f s)
    linarith
  have hB_sum : c * (∑ i : Fin N, fderiv ℝ b (Z i)
        (rieszParticleField 2 Z i - vlasovField 2 f s (Z i)))
      = c * finv * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            plPairH f b s (Z i) (Z j))
        - c * finv * (∑ i : Fin N, plVelDeriv b (Z i)
            (rieszField 2 f s (position (Z i)))) := by
    have hdec := pl_force_pair_decomposition hbase hframe ha hs hN Z
    simpa [hc, hfinv, c, finv, b] using hdec
  have hcombine : c * (∑ i : Fin N, bp_act f Φ s (a s) (Φ 0 s (Z i))) +
        c * (∑ i : Fin N, fderiv ℝ b (Z i)
          (rieszParticleField 2 Z i - vlasovField 2 f s (Z i)))
      = c * finv *
          ((∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              plPairH f b s (Z i) (Z j))
            - (N : ℝ) * (∑ i : Fin N,
                ∫ y : Phase, plPairH f b s y (Z i) ∂(vlasovMeasure f s))
            - (∑ i : Fin N, plVelDeriv b (Z i)
                (rieszField 2 f s (position (Z i))))) := by
    have hcN : c * finv * (N : ℝ) = c := by
      rw [hc, hfinv]
      field_simp [hNne]
    rw [hA_sum, hB_sum]
    calc
      c * (-(∑ i : Fin N,
          ∫ y : Phase, plPairH f b s y (Z i) ∂(vlasovMeasure f s))) +
          (c * finv * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              plPairH f b s (Z i) (Z j))
            - c * finv * (∑ i : Fin N, plVelDeriv b (Z i)
              (rieszField 2 f s (position (Z i)))))
          = c * finv * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              plPairH f b s (Z i) (Z j))
            - c * finv * ((N : ℝ) * (∑ i : Fin N,
                ∫ y : Phase, plPairH f b s y (Z i) ∂(vlasovMeasure f s)))
            - c * finv * (∑ i : Fin N, plVelDeriv b (Z i)
              (rieszField 2 f s (position (Z i)))) := by
              have hneg : c * (-(∑ i : Fin N,
                  ∫ y : Phase, plPairH f b s y (Z i) ∂(vlasovMeasure f s)))
                  = - c * finv * ((N : ℝ) * (∑ i : Fin N,
                      ∫ y : Phase, plPairH f b s y (Z i) ∂(vlasovMeasure f s))) := by
                calc c * (-(∑ i : Fin N,
                      ∫ y : Phase, plPairH f b s y (Z i) ∂(vlasovMeasure f s)))
                    = - c * (∑ i : Fin N,
                        ∫ y : Phase, plPairH f b s y (Z i) ∂(vlasovMeasure f s)) := by ring
                  _ = - (c * finv * (N : ℝ)) * (∑ i : Fin N,
                        ∫ y : Phase, plPairH f b s y (Z i) ∂(vlasovMeasure f s)) := by
                        rw [hcN]
                  _ = - c * finv * ((N : ℝ) * (∑ i : Fin N,
                        ∫ y : Phase, plPairH f b s y (Z i) ∂(vlasovMeasure f s))) := by
                        ring
              rw [hneg]
              ring
      _ = c * finv *
          ((∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              plPairH f b s (Z i) (Z j))
            - (N : ℝ) * (∑ i : Fin N,
                ∫ y : Phase, plPairH f b s y (Z i) ∂(vlasovMeasure f s))
            - (∑ i : Fin N, plVelDeriv b (Z i)
                (rieszField 2 f s (position (Z i))))) := by ring
  rw [hderiv]
  change c * _ = _
  rw [hc_sum, hcombine]
  rw [pl_rpow_neg_half_mul_inv hN]


lemma plTransportDeriv_eq_centered {N : ℕ} {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {Z : Config N} (hZ : IsCollisionFree Z)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hN : 0 < N) :
    let b : Phase → ℝ := plPhysTest Φ a s
    plTransportDeriv T S Φ a s Z
      = - (N : ℝ) ^ (-(3 / 2 : ℝ)) *
            (∑ i : Fin N,
              ∫ y : Phase, plPairH f b s y (Z i) ∂(vlasovMeasure f s))
        + (N : ℝ) ^ (-(3 / 2 : ℝ)) *
            ((∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
                plPairH f b s (Z i) (Z j))
              - ((N : ℝ) - 1) * (∑ i : Fin N,
                  ∫ y : Phase, plPairH f b s y (Z i) ∂(vlasovMeasure f s)))
        - (N : ℝ) ^ (-(3 / 2 : ℝ)) *
            (∑ i : Fin N, plVelDeriv b (Z i)
              (rieszField 2 f s (position (Z i)))) := by
  intro b
  have h := plTransportDeriv_eq_pair_marginal hbase hframe ha hS hZ hs hN
  dsimp only at h
  rw [h]
  ring


lemma plPhysTest_bounds_of_cb {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {A : ℝ}
    (hA : IsCbOneBound (a s) A) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ z : Phase, |plPhysTest Φ a s z| ≤ A) ∧
      (∀ z : Phase, ‖fderiv ℝ (plPhysTest Φ a s) z‖ ≤ B) := by
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  obtain ⟨M, hM0, hM⟩ := bp_flow_back_fderiv_bound hbase hframe
  refine ⟨A * M, mul_nonneg hA.1 hM0, ?_, ?_⟩
  · intro z
    change |a s (Φ 0 s z)| ≤ A
    have h := hA.2.2 (Φ 0 s z)
    have h0 : 0 ≤ ‖fderiv ℝ (a s) (Φ 0 s z)‖ := norm_nonneg _
    linarith
  · intro z
    have ha1 : ContDiff ℝ 1 (a s) := hA.2.1
    have hΦ1 : ContDiff ℝ 1 (fun w : Phase => Φ 0 s w) := bp_flow_back_contDiff hframe hsT
    have hdiff_a : DifferentiableAt ℝ (a s) (Φ 0 s z) :=
      (ha1.differentiable one_ne_zero) _
    have hdiff_Φ : DifferentiableAt ℝ (fun w : Phase => Φ 0 s w) z :=
      (hΦ1.differentiable one_ne_zero) z
    have hcomp : HasFDerivAt (plPhysTest Φ a s)
        ((fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z)) z :=
      hdiff_a.hasFDerivAt.comp z hdiff_Φ.hasFDerivAt
    rw [show fderiv ℝ (plPhysTest Φ a s) z =
        (fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z) from
      hcomp.fderiv]
    calc ‖(fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z)‖
        ≤ ‖fderiv ℝ (a s) (Φ 0 s z)‖ * ‖fderiv ℝ (fun w : Phase => Φ 0 s w) z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ A * M := by
          have h1 : ‖fderiv ℝ (a s) (Φ 0 s z)‖ ≤ A := by
            have := hA.2.2 (Φ 0 s z)
            have ha0 : 0 ≤ |a s (Φ 0 s z)| := abs_nonneg _
            linarith
          exact mul_le_mul h1 (hM s hsT z) (norm_nonneg _) hA.1

lemma pl_bp_act_uniform_abs_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (a : ℝ → Phase → ℝ) (A : ℝ),
      IsCbOneBound (a s) A → ∀ z : Phase,
        |bp_act f Φ s (a s) z| ≤ C * A := by
  obtain ⟨C, hC0, hC⟩ := bp_act_isCbOneBound_uniform hbase hframe
  refine ⟨C, hC0, fun s hs a A hA => ?_⟩
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have hval : ∀ z : Phase, |a s z| ≤ A := by
    intro z
    have h := hA.2.2 z
    have h0 : 0 ≤ ‖fderiv ℝ (a s) z‖ := norm_nonneg _
    linarith
  have hder : ∀ z : Phase, ‖fderiv ℝ (a s) z‖ ≤ A := by
    intro z
    have h := hA.2.2 z
    have h0 : 0 ≤ |a s z| := abs_nonneg _
    linarith
  have hb := hC s hsT (a s) A hA.2.1 hval hder
  intro z
  have h := hb.2.2 z
  have h0 : 0 ≤ ‖fderiv ℝ (bp_act f Φ s (a s)) z‖ := norm_nonneg _
  linarith

lemma pl_field_residual_uniform_abs_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (a : ℝ → Phase → ℝ) (A : ℝ),
      IsCbOneBound (a s) A → ∀ z : Phase,
        |plVelDeriv (plPhysTest Φ a s) z
            (rieszField 2 f s (position z))| ≤ C * A := by
  obtain ⟨M, hM0, hM⟩ := bp_flow_back_fderiv_bound hbase hframe
  obtain ⟨CE, hCE0, hCE⟩ := pl_field_bounded hbase
  refine ⟨M * CE, mul_nonneg hM0 hCE0, fun s hs a A hA z => ?_⟩
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  obtain ⟨B, hB0, hAb, hBb⟩ := plPhysTest_bounds_of_cb hbase hframe hs hA
  -- in fact B = A * M, so use the chain bound with M directly
  have hfd : ‖fderiv ℝ (plPhysTest Φ a s) z‖ ≤ A * M := by
    -- repeat the chain estimate from `plPhysTest_bounds_of_cb`
    have ha1 : ContDiff ℝ 1 (a s) := hA.2.1
    have hΦ1 : ContDiff ℝ 1 (fun w : Phase => Φ 0 s w) := bp_flow_back_contDiff hframe hsT
    have hdiff_a : DifferentiableAt ℝ (a s) (Φ 0 s z) :=
      (ha1.differentiable one_ne_zero) _
    have hdiff_Φ : DifferentiableAt ℝ (fun w : Phase => Φ 0 s w) z :=
      (hΦ1.differentiable one_ne_zero) z
    have hcomp : HasFDerivAt (plPhysTest Φ a s)
        ((fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z)) z :=
      hdiff_a.hasFDerivAt.comp z hdiff_Φ.hasFDerivAt
    rw [show fderiv ℝ (plPhysTest Φ a s) z =
        (fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z) from
      hcomp.fderiv]
    calc ‖(fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z)‖
        ≤ ‖fderiv ℝ (a s) (Φ 0 s z)‖ * ‖fderiv ℝ (fun w : Phase => Φ 0 s w) z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ A * M := by
          have h1 : ‖fderiv ℝ (a s) (Φ 0 s z)‖ ≤ A := by
            have := hA.2.2 (Φ 0 s z)
            have ha0 : 0 ≤ |a s (Φ 0 s z)| := abs_nonneg _
            linarith
          exact mul_le_mul h1 (hM s hsT z) (norm_nonneg _) hA.1
  have hv : ‖rieszField 2 f s (position z)‖ ≤ CE := hCE s hsT (position z)
  have hval : ‖plVelDeriv (plPhysTest Φ a s) z
        (rieszField 2 f s (position z))‖ ≤
      ‖fderiv ℝ (plPhysTest Φ a s) z‖ * ‖rieszField 2 f s (position z)‖ := by
    rw [plVelDeriv_apply]
    calc ‖fderiv ℝ (plPhysTest Φ a s) z (0, rieszField 2 f s (position z))‖
        ≤ ‖fderiv ℝ (plPhysTest Φ a s) z‖ *
            ‖((0 : Pos), rieszField 2 f s (position z))‖ :=
          (fderiv ℝ (plPhysTest Φ a s) z).le_opNorm _
      _ = ‖fderiv ℝ (plPhysTest Φ a s) z‖ * ‖rieszField 2 f s (position z)‖ := by
          simp [Prod.norm_def]
  have hnon : 0 ≤ A := hA.1
  calc |plVelDeriv (plPhysTest Φ a s) z (rieszField 2 f s (position z))|
      = ‖plVelDeriv (plPhysTest Φ a s) z (rieszField 2 f s (position z))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ (A * M) * CE := by
        have h1 := hval.trans (mul_le_mul hfd hv (norm_nonneg _)
          (mul_nonneg hnon hM0))
        simpa [mul_assoc, mul_comm, mul_left_comm] using h1
    _ = (M * CE) * A := by ring


lemma pl_measurableSet_collisionSet (N : ℕ) : MeasurableSet (collisionSet N) := by
  have hpos : ∀ i : Fin N, Continuous (fun Z : Config N => position (Z i)) := by
    intro i
    exact (ContinuousLinearMap.fst ℝ Pos Pos).continuous.comp (continuous_apply i)
  have hset : collisionSet N = ⋃ i, ⋃ j, ⋃ (_ : i ≠ j),
      {Z : Config N | position (Z i) = position (Z j)} := by
    ext Z
    simp [collisionSet]
  rw [hset]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => (isClosed_eq (hpos i) (hpos j)).measurableSet

lemma pl_productLaw_collisionSet_eq_zero {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (N : ℕ) :
    productLaw f s N (collisionSet N) = 0 := by
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have hfin : Measurable (f s) := hbase.measurable_of_mem hsT
  rw [productLaw_eq_withDensity hfin,
    withDensity_apply _ (pl_measurableSet_collisionSet N)]
  rw [Measure.restrict_zero_set (volume_collisionSet_eq_zero N), lintegral_zero_measure]

lemma plTransportDeriv_ae_eq_pair_marginal {N : ℕ} {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hN : 0 < N) :
    let b : Phase → ℝ := plPhysTest Φ a s
    (fun Z : Config N => plTransportDeriv T S Φ a s Z)
      =ᵐ[productLaw f s N]
        fun Z : Config N =>
          (N : ℝ) ^ (-(3 / 2 : ℝ)) *
            ((∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
                plPairH f b s (Z i) (Z j))
              - (N : ℝ) * (∑ i : Fin N,
                  ∫ y : Phase, plPairH f b s y (Z i) ∂(vlasovMeasure f s))
              - (∑ i : Fin N, plVelDeriv b (Z i)
                  (rieszField 2 f s (position (Z i))))) := by
  intro b
  filter_upwards [compl_mem_ae_iff.mpr (pl_productLaw_collisionSet_eq_zero hbase hs N)]
    with Z hZ
  have hfree : IsCollisionFree Z := (isCollisionFree_iff_not_mem_collisionSet Z).mpr hZ
  exact plTransportDeriv_eq_pair_marginal hbase hframe ha hS hfree hs hN


lemma pl_spatialDensity_bound24 {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f s x| ≤ Cρ := by
  obtain ⟨Cf, hCf0, hCf⟩ := pl_decay_value24 hbase
  let K : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(6 : ℝ)) ∂(volume : Measure Pos)
  have hKint : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-(6 : ℝ)))
      (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 6) (by norm_num)
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact integral_nonneg fun v => Real.rpow_nonneg (by positivity) _
  refine ⟨Cf * K, mul_nonneg hCf0 hK0, fun s hs x => ?_⟩
  have hf_int : Integrable (fun v : Pos => f s (x, v)) (volume : Measure Pos) :=
    hbase.classical.spatialDensity_integrable s hs x
  have hf_norm_int : Integrable (fun v : Pos => ‖f s (x, v)‖) (volume : Measure Pos) :=
    hf_int.norm
  have hbound_int : Integrable
      (fun v : Pos => Cf * (1 + ‖v‖ ^ 2) ^ (-(6 : ℝ))) (volume : Measure Pos) :=
    hKint.const_mul Cf
  have h1 : |spatialDensity f s x| = ‖∫ v : Pos, f s (x, v)‖ := by
    rw [spatialDensity]
    exact (Real.norm_eq_abs _).symm
  rw [h1]
  calc ‖∫ v : Pos, f s (x, v)‖
      ≤ ∫ v : Pos, ‖f s (x, v)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : Pos, Cf * (1 + ‖v‖ ^ 2) ^ (-(6 : ℝ)) := by
        apply integral_mono hf_norm_int hbound_int
        intro v
        exact (hCf s hs (x, v)).trans
          (mul_le_mul_of_nonneg_left (bp_jb_neg24_le_velocity x v) hCf0)
    _ = Cf * K := by
        dsimp [K]
        rw [integral_const_mul]

lemma pl_spatialDensity_nonneg {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (x : Pos) : 0 ≤ spatialDensity f s x := by
  unfold spatialDensity
  exact integral_nonneg fun v => (hbase.positive s hs (x, v)).le

lemma pl_spatialDensity_integral_one {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    (∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos)) = 1 := by
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have hprod : Integrable (fun p : Pos × Pos => (f s p : ℝ))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod Pos Pos]
    exact hbase.classical.integrable s hsT
  have hFub := integral_prod (fun p : Pos × Pos => f s p) hprod
  calc
    (∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos))
        = ∫ x : Pos, (∫ v : Pos, f s (x, v) ∂(volume : Measure Pos))
            ∂(volume : Measure Pos) := rfl
    _ = ∫ p : Pos × Pos, f s p ∂(volume.prod volume) := hFub.symm
    _ = ∫ z : Phase, f s z ∂(volume : Measure Phase) := by
        rw [← Measure.volume_eq_prod Pos Pos]
    _ = 1 := pathLoss_integral_one_proof hbase hsT


end

end RieszChaos.ProofsB
