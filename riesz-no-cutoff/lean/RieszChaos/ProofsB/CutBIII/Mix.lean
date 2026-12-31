module

public import RieszChaos.ProofsB.CutBIII.Defs
public import RieszChaos.ProofsB.CutBIII.FlowAux
public import RieszChaos.ProofsB.Zero.ZlgScore
public import RieszChaos.ProofsB.Zero.ZlgDeriv
public import RieszChaos.Proofs.RegKernelVelocity
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpKernelGainWeight
public import RieszChaos.ProofsB.FlatVlasovFrame
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom03

/-!
# Law decay and symbol growth for arbitrary `D : CutTrial`

Both regimes of `CutTrial` are treated without assuming a `BaseProfile` in
the mixture branch:

* in the exact-law branch the weighted decay of `F = g` is read off from
  `BaseProfile.schwartz`;
* in the mixture branch `F N = (1 - η_N) g + η_N G ∘ Φ_{0,·}` and the
  weighted decay of `G ∘ Φ_{0,·}` follows from the crude linear flow
  displacement and the rapid decay of `G`;
* the mixture symbol `a N = velocityScore (F N)` is controlled globally in
  phase by the `Zero` derivative bounds for `zlgF`, after identifying the
  clamped flow with the chosen FlatProfile flow.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII

open RieszChaos
open RieszChaos.ProofsB

/-- The mixture parameter `min (1/2) (N^{-2})`. -/
noncomputable def cutMixEta (N : ℕ) : ℝ :=
  min (1 / 2 : ℝ) ((N : ℝ) ^ (-2 : ℝ))

lemma cutMixEta_nonneg (N : ℕ) : 0 ≤ cutMixEta N :=
  le_min (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

lemma cutMixEta_le_half (N : ℕ) : cutMixEta N ≤ 1 / 2 := min_le_left _ _

lemma cutMixEta_eq_rpow {N : ℕ} (hN : 2 ≤ N) :
    cutMixEta N = (N : ℝ) ^ (-2 : ℝ) := by
  unfold cutMixEta
  have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpow : (N : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) h2 (by norm_num)
  have h2val : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  rw [h2val] at hpow
  exact min_eq_right (by linarith)

/-! ## Flat-profile packaging of a `CutMixture` -/

/-- The envelope `G` chosen from `CutMixture.mixture`. -/
noncomputable def mixG {α T : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {F : ℕ → ℝ → Phase → ℝ} (hm : CutMixture α T g Φ F) : Phase → ℝ :=
  Classical.choose hm.mixture

lemma mixG_spec {α T : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {F : ℕ → ℝ → Phase → ℝ} (hm : CutMixture α T g Φ F) :
    (∀ z, 0 < mixG hm z) ∧ ContDiff ℝ (⊤ : ℕ∞) (mixG hm) ∧
    Integrable (mixG hm) ∧ (∫ z, mixG hm z) = 1 ∧
    (∀ n k : ℕ, ∃ C : ℝ, ∀ z, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ n (mixG hm) z‖ ≤ C) ∧
    (∀ n : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ n (mixG hm) z‖ ≤ C * mixG hm z) ∧
    (∃ C : ℝ, ∀ z, g 0 z ≤ C * mixG hm z ^ 2) ∧
    (∀ (N : ℕ) t z, t ∈ profileTimeInterval T →
      let η := min (1 / 2 : ℝ) ((N : ℝ) ^ (-2 : ℝ))
      F N t z = (1 - η) * g t z + η * mixG hm (Φ 0 t z)) :=
  Classical.choose_spec hm.mixture

/-- A `CutMixture` profile `g` is a `FlatProfile`. -/
def flatProfile_of_cutMixture {α T : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {F : ℕ → ℝ → Phase → ℝ} (hT : 0 < T) (hm : CutMixture α T g Φ F) :
    FlatProfile α T g where
  hT := hT
  nonnegative := hm.nonnegative
  classical := hm.classical
  schwartz := hm.schwartz
  initial_mass_one := hm.mass
  flat := hm.flat

/-- The chosen envelope is a `ZlgEnvelope` for `g`. -/
lemma zlgEnvelope_of_cutMixture {α T : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {F : ℕ → ℝ → Phase → ℝ} (hm : CutMixture α T g Φ F) :
    ZlgEnvelope g (mixG hm) where
  pos := (mixG_spec hm).1
  smooth := (mixG_spec hm).2.1
  integrable := (mixG_spec hm).2.2.1
  mass := (mixG_spec hm).2.2.2.1
  decay := by
    intro n k
    obtain ⟨C, hC⟩ := (mixG_spec hm).2.2.2.2.1 n k
    exact ⟨C, fun z => hC z⟩
  logDeriv := by
    intro n
    obtain ⟨C, hC⟩ := (mixG_spec hm).2.2.2.2.2.1 n
    exact ⟨C, fun z => hC z⟩
  dom := by
    obtain ⟨C, hC⟩ := (mixG_spec hm).2.2.2.2.2.2.1
    exact ⟨C, fun z => hC z⟩

/-- In the mixture branch, the clamped flow `D.flow.Φ` is the chosen
`zlgPhi` flow of the underlying `FlatProfile`. -/
lemma cutMixture_flow_eq_zlgPhi (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    D.flow.Φ = zlgPhi D.hα (flatProfile_of_cutMixture D.hT hm) := by
  let hf : FlatProfile D.α D.T D.g := flatProfile_of_cutMixture D.hT hm
  have hφz : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (FlatM4.pr_G D.α D.T D.g))
      (zlgPhi D.hα hf) := (zlgPhi_spec D.hα hf).2
  have hprG : flowClampedRieszField D.α D.T D.g = FlatM4.pr_G D.α D.T D.g := by
    funext t x
    simp [flowClampedRieszField, FlatM4.pr_G]
  have hφD : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (FlatM4.pr_G D.α D.T D.g)) D.flow.Φ := by
    simpa [hprG] using D.clamped
  obtain ⟨hFc, hFd, hDF, K, hKb⟩ := FlatM4.pr_F_facts D.hα hf
  have hF_lip : ∀ t, LipschitzWith K
      (CoulombCutoff.vlasovField (FlatM4.pr_G D.α D.T D.g) t) :=
    fun t => CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hFd hKb t
  exact CoulombCutoff.timedepFlow_unique hF_lip hφD hφz

/-- The law of the mixture branch equals `zlgF` at the mixing rate `cutMixEta`. -/
lemma cutMixture_F_eq_zlgF (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (N : ℕ) {t : ℝ} (ht : t ∈ profileTimeInterval D.T) :
    D.F N t = zlgF D.hα (flatProfile_of_cutMixture D.hT hm) (mixG hm) (cutMixEta N) t := by
  let hf : FlatProfile D.α D.T D.g := flatProfile_of_cutMixture D.hT hm
  have hflow := cutMixture_flow_eq_zlgPhi D hm
  funext z
  have hformula := (mixG_spec hm).2.2.2.2.2.2.2 N t z ht
  have hη : min (1 / 2 : ℝ) ((N : ℝ) ^ (-2 : ℝ)) = cutMixEta N := rfl
  rw [hη] at hformula
  have hgG : mixG hm (D.flow.Φ 0 t z) = zlgG D.hα hf (mixG hm) t z := by
    unfold zlgG
    have hpt : D.flow.Φ 0 t z = zlgPhi D.hα hf 0 t z := by
      have h1 := congrFun hflow 0
      have h2 := congrFun h1 t
      exact congrFun h2 z
    exact congrArg (mixG hm) hpt
  calc D.F N t z = (1 - cutMixEta N) * D.g t z + cutMixEta N * mixG hm (D.flow.Φ 0 t z) := hformula
    _ = (1 - cutMixEta N) * D.g t z + cutMixEta N * zlgG D.hα hf (mixG hm) t z := by rw [hgG]
    _ = zlgF D.hα hf (mixG hm) (cutMixEta N) t z := rfl

/-! ## Weighted decay helpers -/

lemma jb_le_two_mul_one_add_norm (z : Phase) :
    japaneseBracket z ≤ 2 * (1 + ‖z‖) := by
  have h := RieszChaos.I1.japaneseBracket_le_one_add_two_norm z
  nlinarith [norm_nonneg z]

/-- Clamped field bound from a field bound on the profile interval. -/
lemma vlasovField_clamped_norm_le
    {α T : ℝ} {g : ℝ → Phase → ℝ} (hT : 0 < T)
    {CE : ℝ} (hCE0 : 0 ≤ CE) (hfield : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α g t x‖ ≤ CE)
    (t : ℝ) (z : Phase) :
    ‖CoulombCutoff.vlasovField (flowClampedRieszField α T g) t z‖ ≤ ‖z‖ + CE := by
  have hmem : flowClamp T t ∈ profileTimeInterval T := flowClamp_mem hT t
  have hE : ‖rieszField α g (flowClamp T t) (position z)‖ ≤ CE := hfield _ hmem _
  change max ‖velocity z‖ ‖rieszField α g (flowClamp T t) (position z)‖ ≤ ‖z‖ + CE
  have hv : ‖velocity z‖ ≤ ‖z‖ := by
    rw [Prod.norm_def]
    exact le_max_right _ _
  exact max_le (by linarith [hv, hCE0]) (by linarith [hE, norm_nonneg z])

/-- The law family `D.F` has uniform weighted decay in both regimes. -/
theorem cutLawDecay_of_cutTrial (D : CutTrial) : CutLawDecay D.T D.F := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN s hs
    exact D.meas N hN s (profileTimeInterval_subset hs)
  · intro N hN s hs
    exact D.prob N hN s (profileTimeInterval_subset hs)
  · intro k
    rcases D.regime with ⟨hFg, hbase, hreg1⟩ | ⟨hm, _⟩
    · obtain ⟨C, hC0, hC⟩ := hbase.schwartz.bound 0 k
      refine ⟨C, hC0, fun N hN s hs z => ?_⟩
      have ht : s ∈ profileTimeInterval D.T := profileTimeInterval_subset hs
      have hb := hC s ht z
      rw [norm_iteratedFDeriv_zero] at hb
      rw [hFg N]
      exact hb
    · let hf : FlatProfile D.α D.T D.g := flatProfile_of_cutMixture D.hT hm
      obtain ⟨hGpos, hGdiff, hGint, hGmass, hGdecay, hGlog, hGdom, hFformula⟩ :=
        mixG_spec hm
      obtain ⟨CE, hCE0, hCE⟩ := zfl_exists_rieszFieldIter_bound D.hα hf 0
      have hfield : ∀ t ∈ profileTimeInterval D.T, ∀ x : Pos,
          ‖rieszField D.α D.g t x‖ ≤ CE := by
        intro t ht x
        have h := hCE t ht x
        rwa [norm_iteratedFDeriv_zero] at h
      have hFval := vlasovField_clamped_norm_le (α := D.α) (T := D.T) (g := D.g)
        D.hT hCE0 hfield
      obtain ⟨Cdisp, hCdisp0, hCdisp⟩ :=
        flow_disp_linear_bound (hφ := D.clamped) (CE := CE) hCE0 hFval
          (L := D.T + 1) (by linarith [D.hT])
      obtain ⟨Cg, hCg0, hCg⟩ := hm.schwartz.bound 0 k
      obtain ⟨CG, hCG⟩ := hGdecay 0 k
      have hCG0 : 0 ≤ CG := by
        have h0 := hCG 0
        rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hGpos 0).le] at h0
        have hpow0 : 0 ≤ (1 + ‖(0 : Phase)‖) ^ k := by positivity
        have hmul0 : 0 ≤ (1 + ‖(0 : Phase)‖) ^ k * mixG hm 0 :=
          mul_nonneg hpow0 (hGpos 0).le
        linarith
      have hCg0' := hCg0
      let Cconst : ℝ := Cg + (2 + 2 * Cdisp) ^ k * CG
      have hCconst0 : 0 ≤ Cconst := by
        dsimp [Cconst]
        refine add_nonneg hCg0 ?_
        exact mul_nonneg (pow_nonneg (by linarith) k) hCG0
      refine ⟨Cconst, hCconst0, fun N hN s hs z => ?_⟩
      have ht : s ∈ profileTimeInterval D.T := profileTimeInterval_subset hs
      have hη0 : 0 ≤ cutMixEta N := cutMixEta_nonneg N
      have hη1 : cutMixEta N ≤ 1 := by linarith [cutMixEta_le_half N]
      have hF := hFformula N s z ht
      have hηeq : min (1 / 2 : ℝ) ((N : ℝ) ^ (-2 : ℝ)) = cutMixEta N := rfl
      rw [hηeq] at hF
      -- bounds for the two summands
      have hgt : japaneseBracket z ^ k * ‖D.g s z‖ ≤ Cg := by
        have h := hCg s ht z
        rw [norm_iteratedFDeriv_zero] at h
        exact h
      have hw : ‖mixG hm (D.flow.Φ 0 s z)‖ ≤ mixG hm (D.flow.Φ 0 s z) := by
        rw [Real.norm_of_nonneg (hGpos (D.flow.Φ 0 s z)).le]
      have hjbz : japaneseBracket z ^ k * ‖mixG hm (D.flow.Φ 0 s z)‖ ≤
          (2 + 2 * Cdisp) ^ k * CG := by
        set w : Phase := D.flow.Φ 0 s z with hwdef
        have hs0 : |s - 0| ≤ D.T + 1 := by
          rw [sub_zero, abs_of_nonneg hs.1]
          linarith [hs.2]
        have hzw : ‖D.flow.Φ s 0 w‖ ≤ Cdisp * (1 + ‖w‖) := hCdisp s 0 hs0 w
        have hcomp : D.flow.Φ s 0 w = z := by
          -- flow composition through 0
          let hf2 : FlatProfile D.α D.T D.g := flatProfile_of_cutMixture D.hT hm
          obtain ⟨hFc, hFd, hDF, K, hKb⟩ := FlatM4.pr_F_facts D.hα hf2
          have hF_lip : ∀ t, LipschitzWith K
              (CoulombCutoff.vlasovField (FlatM4.pr_G D.α D.T D.g) t) :=
            fun t => CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hFd hKb t
          have hprG : flowClampedRieszField D.α D.T D.g = FlatM4.pr_G D.α D.T D.g := by
            funext t x
            simp [flowClampedRieszField, FlatM4.pr_G]
          have hφD : CoulombCutoff.IsTimeDepFlow
              (CoulombCutoff.vlasovField (FlatM4.pr_G D.α D.T D.g)) D.flow.Φ := by
            simpa [hprG] using D.clamped
          have h0mem : (0 : ℝ) ∈ profileTimeInterval D.T :=
            ⟨le_rfl, by linarith [D.hT]⟩
          have hsP : s ∈ profileTimeInterval D.T := ht
          have hcomp' := CoulombCutoff.timedepFlow_comp hFc hF_lip hφD s 0 s z
          -- hcomp' : Φ s s z = Φ s 0 (Φ 0 s z)
          simpa [hwdef, hφD.self] using hcomp'.symm
        have hzle : ‖z‖ ≤ Cdisp * (1 + ‖w‖) := by
          simpa [hcomp] using hzw
        have hjbz' : japaneseBracket z ≤ (2 + 2 * Cdisp) * (1 + ‖w‖) := by
          have hjb := jb_le_two_mul_one_add_norm z
          have hS0 : 0 ≤ 1 + ‖w‖ := by positivity
          have hS1 : (1 : ℝ) ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
          calc japaneseBracket z ≤ 2 * (1 + ‖z‖) := hjb
            _ ≤ 2 * (1 + Cdisp * (1 + ‖w‖)) := by gcongr
            _ ≤ (2 + 2 * Cdisp) * (1 + ‖w‖) := by nlinarith [hCdisp0, hS0, hS1]
        have hpow : japaneseBracket z ^ k ≤
            ((2 + 2 * Cdisp) * (1 + ‖w‖)) ^ k :=
          pow_le_pow_left₀ (by linarith [RieszChaos.Proofs.pr_jb_one_le z]) hjbz' k
        have hpow2 : ((2 + 2 * Cdisp) * (1 + ‖w‖)) ^ k =
            (2 + 2 * Cdisp) ^ k * (1 + ‖w‖) ^ k := by rw [mul_pow]
        have hwG : ‖mixG hm w‖ ≤ mixG hm w := by
          rw [Real.norm_of_nonneg (hGpos w).le]
        have hGnn : 0 ≤ mixG hm w := (hGpos w).le
        have hGdec := hCG w
        rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hGnn] at hGdec
        have hpow_nn : 0 ≤ japaneseBracket z ^ k :=
          pow_nonneg (by linarith [RieszChaos.Proofs.pr_jb_one_le z]) k
        calc japaneseBracket z ^ k * ‖mixG hm w‖
            ≤ japaneseBracket z ^ k * mixG hm w := by
              exact mul_le_mul_of_nonneg_left hwG hpow_nn
          _ ≤ ((2 + 2 * Cdisp) * (1 + ‖w‖)) ^ k * mixG hm w := by
              exact mul_le_mul_of_nonneg_right hpow hGnn
          _ = (2 + 2 * Cdisp) ^ k * ((1 + ‖w‖) ^ k * mixG hm w) := by rw [hpow2]; ring
          _ ≤ (2 + 2 * Cdisp) ^ k * CG :=
              mul_le_mul_of_nonneg_left hGdec (pow_nonneg (by linarith) k)
      have hFbound : japaneseBracket z ^ k * ‖D.F N s z‖ ≤
          Cg + (2 + 2 * Cdisp) ^ k * CG := by
        have hexpand : D.F N s z =
            (1 - cutMixEta N) * D.g s z + cutMixEta N * mixG hm (D.flow.Φ 0 s z) := by
          simpa using hF
        have h1 : ‖(1 - cutMixEta N) * D.g s z‖ ≤ ‖D.g s z‖ := by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
        have h2 : ‖cutMixEta N * mixG hm (D.flow.Φ 0 s z)‖ ≤
            ‖mixG hm (D.flow.Φ 0 s z)‖ := by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hη0]
          exact mul_le_of_le_one_left (norm_nonneg _) hη1
        have hjb0 : 0 ≤ japaneseBracket z ^ k :=
          pow_nonneg (by linarith [RieszChaos.Proofs.pr_jb_one_le z]) k
        have hnormF : ‖D.F N s z‖ ≤
            ‖D.g s z‖ + ‖mixG hm (D.flow.Φ 0 s z)‖ := by
          rw [hexpand]
          exact (norm_add_le _ _).trans (add_le_add h1 h2)
        calc japaneseBracket z ^ k * ‖D.F N s z‖
            ≤ japaneseBracket z ^ k *
                (‖D.g s z‖ + ‖mixG hm (D.flow.Φ 0 s z)‖) :=
              mul_le_mul_of_nonneg_left hnormF hjb0
          _ = japaneseBracket z ^ k * ‖D.g s z‖ +
                japaneseBracket z ^ k * ‖mixG hm (D.flow.Φ 0 s z)‖ := by ring
          _ ≤ Cg + (2 + 2 * Cdisp) ^ k * CG := add_le_add hgt hjbz
      simpa [Cconst] using hFbound

end RieszChaos.ProofsB.CutBIII
