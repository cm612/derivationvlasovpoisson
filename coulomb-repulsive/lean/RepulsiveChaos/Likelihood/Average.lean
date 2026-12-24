module
public import RepulsiveChaos.Likelihood.Stop
public import RepulsiveChaos.Infra.Scales
public import RepulsiveChaos.Likelihood.PrimitiveProof
public import RepulsiveChaos.Likelihood.VisitProof
public import RepulsiveChaos.Likelihood.ShellProof
public import RepulsiveChaos.Likelihood.ProductTestProof
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal

/-- A fixed smooth scalar radial cutoff as in L254, with constant inner and
outer plateaux. It is constructed in radialCutoff_exists. -/
structure RadialCutoff (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) χ
  range : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1
  inner : ∀ r ≤ 1, χ r = 1
  outer : ∀ r ≥ 2, χ r = 0

theorem radialCutoff_exists : ∃ χ : ℝ → ℝ, RadialCutoff χ := by
  refine ⟨fun r => Real.smoothTransition (2 - r), ⟨?_, ?_, ?_, ?_⟩⟩
  · exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  · intro r
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro r hr
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · intro r hr
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

noncomputable def radialForce (χ : ℝ → ℝ) (K : Pos → Pos) (r : ℝ) (x : Pos) : Pos :=
  χ (‖x‖/r) • K x

noncomputable def nearForce (χ : ℝ → ℝ) (δ σ : ℝ) (N : ℕ) : Pos → Pos :=
  radialForce χ (coreForce (coreRadius δ N) σ) (radiusR δ N)

noncomputable def middleForce (χ : ℝ → ℝ) (δ σ : ℝ) (N : ℕ) (x : Pos) : Pos :=
  radialForce χ (coreForce (coreRadius δ N) σ) (avgTau δ N) x -
    nearForce χ δ σ N x

noncomputable def outerForce (χ : ℝ → ℝ) (δ σ : ℝ) (N : ℕ) (x : Pos) : Pos :=
  coreForce (coreRadius δ N) σ x -
    radialForce χ (coreForce (coreRadius δ N) σ) (avgTau δ N) x

/-- Reference transport data supplied by referenceFlow_exists (S2/F3).
Every estimate quantifies over this witness, not an arbitrary path. -/
def TransportsReference (T pad : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) : Prop :=
  ReferenceFlow T pad f φ ∧
  ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
    (markLaw f t).map (φ s t) = markLaw f s

def averagingWindow (T pad τ t : ℝ) : Prop :=
  t ∈ Icc 0 T ∧ Icc t (t+τ) ⊆ paddedWindow T pad ∧ 0 < τ

noncomputable def primitiveP (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (K : Pos → Pos) (N : ℕ) (τ t : ℝ) (z z' : Phase) : ℝ :=
  charge N * ∫ u in Icc 0 τ, (1-u/τ) *
    centredScore f K (t+u) (φ (t+u) t z) (φ (t+u) t z')

noncomputable def primitiveB (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (K : Pos → Pos) (N : ℕ) (τ t : ℝ) (z z' : Phase) : ℝ :=
  charge N * ∫ u in Icc 0 τ, τ⁻¹ *
    centredScore f K (t+u) (φ (t+u) t z) (φ (t+u) t z')

/-- A01: both primitive kernels are centred and satisfy their exact derivative
on reference paths. The force is continuous bounded odd, which includes true
soft core. F4 supplies cancellation; S2 supplies transport. -/
theorem primitive_transport {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ)
    (K : Pos → Pos) (hK : Continuous K) (hodd : ∀ x, K (-x) = -K x)
    (hKb : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖K x‖ ≤ B)
    (N : ℕ) (τ t : ℝ) (ht : averagingWindow T pad τ t) :
    (∀ Q ∈ ({primitiveP f φ K N τ t, primitiveB f φ K N τ t} :
        Set (Phase → Phase → ℝ)), Measurable (Function.uncurry Q) ∧
        (∀ z z', Q z z' = Q z' z) ∧
        ∀ z, Integrable (Q z) (markLaw f t) ∧
          (∫ z', Q z z' ∂markLaw f t) = 0) ∧
    ∀ z z', HasDerivAt (fun u =>
      primitiveP f φ K N τ u (φ u t z) (φ u t z'))
      (-charge N * centredScore f K t z z' + primitiveB f φ K N τ t z z') t := by
  obtain ⟨hflow, hmap⟩ := hφ
  obtain ⟨B, hB0, hBb⟩ := hKb
  obtain ⟨htT, hcov, hτ⟩ := ht
  have hpad : 0 < pad := hf.pad_pos
  have htW : t ∈ paddedWindow T pad := by
    refine ⟨?_, ?_⟩
    · linarith [htT.1]
    · linarith [htT.2]
  have hmapt : ∀ s ∈ paddedWindow T pad, (markLaw f t).map (φ s t) = markLaw f s :=
    fun s hs => hmap t htW s hs
  have hKb' : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖K x‖ ≤ B := ⟨B, hB0, hBb⟩
  have hb1 : ∀ u ∈ Icc (0:ℝ) τ, ‖(fun u : ℝ => 1 - u / τ) u‖ ≤ 1 := by
    intro u hu
    have h0 : 0 ≤ u / τ := div_nonneg hu.1 hτ.le
    have h1 : u / τ ≤ 1 := (div_le_one hτ).2 hu.2
    show ‖1 - u / τ‖ ≤ 1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hbB : ∀ u ∈ Icc (0:ℝ) τ, ‖(fun _ : ℝ => τ⁻¹) u‖ ≤ τ⁻¹ := by
    intro u _
    show ‖τ⁻¹‖ ≤ τ⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.2 hτ.le)]
  have key : ∀ (w : ℝ → ℝ) (Wb : ℝ), Continuous w → 0 ≤ Wb →
      (∀ u ∈ Icc (0:ℝ) τ, ‖w u‖ ≤ Wb) → ∀ (N : ℕ) (Q : Phase → Phase → ℝ),
      (∀ z z', Q z z' = charge N * ∫ u in Icc (0:ℝ) τ,
        w u * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) →
      (Measurable (Function.uncurry Q) ∧ (∀ z z', Q z z' = Q z' z) ∧
        ∀ z, Integrable (Q z) (markLaw f t) ∧ (∫ z', Q z z' ∂markLaw f t) = 0) := by
    intro w Wb hw hWb0 hwb N Q hQ
    refine ⟨?_, ?_, fun z => ?_⟩
    · have hU : Function.uncurry Q = fun p : Phase × Phase => charge N *
          ∫ u in Icc (0:ℝ) τ, w u * centredScore f K (t + u) (φ (t + u) t p.1) (φ (t + u) t p.2) :=
        funext fun p => hQ p.1 p.2
      rw [hU]
      exact (tp_prim_measurable hf hK hodd hBb hB0 hflow hτ htW hcov hw).const_mul _
    · intro z z'
      rw [hQ, hQ]
      congr 1
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      have hs : t + u ∈ paddedWindow T pad := hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
      beta_reduce
      rw [tp_centredScore_symm hf hodd hs (φ (t + u) t z) (φ (t + u) t z')]
    · have hQz : Q z = fun z' => charge N * ∫ u in Icc (0:ℝ) τ,
          w u * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z') :=
        funext fun z' => hQ z z'
      have h := tp_prim_int_centred hf hK hodd hKb' hflow hτ htW hcov hmapt hw hWb0 hwb z
      simp only [hQz]
      refine ⟨h.1.const_mul _, ?_⟩
      rw [integral_const_mul, h.2, mul_zero]
  refine ⟨?_, ?_⟩
  · intro Q hQ
    rcases hQ with rfl | hQ
    · exact key (fun u => 1 - u / τ) 1 (by fun_prop) zero_le_one hb1 N _ (fun z z' => rfl)
    · rcases hQ with rfl
      exact key (fun _ => τ⁻¹) τ⁻¹ continuous_const (inv_nonneg.2 hτ.le) hbB N _
        (fun z z' => rfl)
  · intro z z'
    have hd := (tp_prim_deriv hf hK hodd hBb hB0 hflow hτ htW hcov z z').const_mul (charge N)
    unfold primitiveP primitiveB
    convert hd using 1
    ring

/-- A02: co-moving visit estimate (no bound on absolute initial speeds).
The proof is uniform on padded short intervals. -/
theorem characteristic_visit (T pad C c Cball : ℝ) (hb : 0 < Cball) :
    ∃ Cvis τ₀ : ℝ, 0 < Cvis ∧ 0 < τ₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ t τ r : ℝ, averagingWindow T pad τ t → τ ≤ τ₀ → 0 < r → r ≤ τ →
      ∀ z z' : Phase,
        (∫ u in Icc 0 τ, (if ‖(φ (t+u) t z).1-(φ (t+u) t z').1‖ ≤ Cball*r then
          min 1 (r+‖(φ (t+u) t z).2-(φ (t+u) t z').2‖) else 0)) ≤ Cvis*r := by
  obtain ⟨Cvis', τ₀', h1, h2, H⟩ := visit_bound_exists T pad C c Cball hb
  refine ⟨Cvis', τ₀', h1, h2, fun f hf φ hφ t τ r ht hτ0 hr hrτ z z' => ?_⟩
  obtain ⟨htT, hcov, hτpos⟩ := ht
  exact H f hf φ hφ.1 t τ r htT hcov hτpos hτ0 hr hrτ z z'

/-- A03: shell estimates for both weighted primitive kernels, including projections.
A shell K is supported in the ball Cr, bounded by C/r² and odd continuous;
this also includes the physical ball at epsilon. -/
theorem primitive_shell_bounds (T pad C c Cball CK : ℝ)
    (hb : 0 < Cball) (hCK : 0 < CK) :
    ∃ B τ₀ : ℝ, 0 < B ∧ 0 < τ₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ t τ r : ℝ, averagingWindow T pad τ t → τ ≤ τ₀ → 0 < r → r ≤ τ →
      ∀ K : Pos → Pos, Continuous K → (∀ x, K (-x) = -K x) →
        (∀ x, Cball*r < ‖x‖ → K x = 0) → (∀ x, ‖K x‖ ≤ CK/r^2) →
      ∀ N : ℕ, 1 ≤ N →
      ∀ Q ∈ ({primitiveP f φ K N τ t, fun z z' => τ*primitiveB f φ K N τ t z z'} :
          Set (Phase → Phase → ℝ)),
        (∀ z z', |Q z z'| ≤ B*charge N/r) ∧
        (∀ z, Integrable (fun z' => |Q z z'|) (markLaw f t) ∧
          (∫ z', |Q z z'| ∂markLaw f t) ≤ B*charge N*τ*r) := by
  obtain ⟨Cvis, τ₀A, hCvis, hτ₀A, hvis⟩ := visit_bound_exists T pad C c Cball hb
  refine ⟨2 * |C| * (1 + Cball) * CK * Cvis + 7 * shellK2 C c Cball CK + 1, min τ₀A 1,
    ?_, lt_min hτ₀A one_pos, ?_⟩
  · have h1 : 0 ≤ 1 + Cball := by linarith
    have h2 : 0 ≤ shellK2 C c Cball CK := shellK2_nonneg hb.le hCK.le
    have h0 : 0 ≤ 2 * |C| * (1 + Cball) * CK * Cvis :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg C)) h1) hCK.le)
        hCvis.le
    linarith
  · intro f hf φ hT t τ r ht hτ0 hr hrτ K hKc hKodd hKs hKb N _hN Q hQ
    obtain ⟨hflow, hmT⟩ := hT
    obtain ⟨htT, hcov, hτpos⟩ := ht
    have hτA : τ ≤ τ₀A := hτ0.trans (min_le_left _ _)
    have hτ1 : τ ≤ 1 := hτ0.trans (min_le_right _ _)
    have ht' : t ∈ paddedWindow T pad := hcov ⟨le_refl t, by linarith⟩
    have hV := hvis f hf φ hflow t τ r htT hcov hτpos hτA hr hrτ
    have hS := shell_final hf hb hCK hCvis hflow (fun s hs => hmT t ht' s hs) ht' hcov hτpos
      hτ1 hr hrτ hKc hKodd hKs hKb hV N
    have hB2 : ∀ z z' : Phase, τ * primitiveB f φ K N τ t z z' = charge N *
        (∫ u in Icc (0:ℝ) τ, (fun _ : ℝ => (1:ℝ)) u *
          centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) := by
      intro z z'
      have hτne : τ ≠ 0 := hτpos.ne'
      unfold primitiveB
      rw [integral_const_mul]
      simp only [one_mul]
      field_simp
    rcases hQ with rfl | rfl
    · exact hS (fun u => 1 - u / τ) (by fun_prop) (fun u hu => by
        have h1 : 0 ≤ u / τ := div_nonneg hu.1 hτpos.le
        have h2 : u / τ ≤ 1 := (div_le_one hτpos).2 hu.2
        rw [abs_le]
        constructor <;> linarith)
    · simp only [hB2]
      exact hS (fun _ => 1) continuous_const (fun u _ => by simp)

/-- A03: separate centred GLZ bounds with a strict gain. P and B use the
near and middle physical forces, not arbitrary kernels. A02/A03 and P4. -/
theorem primitive_product_test (δ σ T pad Cdata cdata confidence : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < confidence) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ t ∈ Icc 0 T, averagingWindow T pad (avgTau δ N) t ∧
      ∃ G : Set (Config N), SampleGood δ confidence 1 (productLaw f t N) G ∧
        ∀ Z ∈ G,
          ∀ K ∈ ({nearForce χ δ σ N,middleForce χ δ σ N} : Set (Pos → Pos)),
            |pairSum Finset.univ (primitiveP f φ K N (avgTau δ N) t) Z| ≤
              likelihoodScale δ N * avgTau δ N * (N:ℝ)^(-γ) ∧
            |pairSum Finset.univ (primitiveB f φ K N (avgTau δ N) t) Z| ≤
              likelihoodScale δ N * (N:ℝ)^(-γ) := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨1, one_pos, 0, fun f hf => absurd hf.pad_pos (not_lt.2 hp)⟩
  have hχ' : PCRadial χ := ⟨hχ.smooth, hχ.range, hχ.inner, hχ.outer⟩
  have hσ1 : σ < 1 := by linarith
  have mid_eq : ∀ N : ℕ, ∀ x : Pos, middleForce χ δ σ N x =
      (χ (‖x‖ / avgTau δ N) - χ (‖x‖ / radiusR δ N)) • coreForce (coreRadius δ N) σ x :=
    fun N x => by simp only [middleForce, nearForce, radialForce, sub_smul]
  have hpc : ∀ N : ℕ, 2 ≤ N → ∃ M : ℕ, ∃ P1 P2 : ℕ → Pos → Pos,
      (∀ x, nearForce χ δ σ N x = ∑ j ∈ Finset.range (M + 1), P1 j x) ∧
      (∀ x, middleForce χ δ σ N x = ∑ j ∈ Finset.range (M + 1), P2 j x) ∧
      pcPieceProps δ N M P1 ∧ pcPieceProps δ N M P2 ∧
      2 * avgTau δ N ≤ 2 ^ M * coreRadius δ N ∧
      2 ^ M * coreRadius δ N < 4 * avgTau δ N := by
    intro N hN
    have hN1 : 1 ≤ N := by omega
    have hε := (pc_pos_radius (δ := δ) hN1).1
    have hτ := (pc_pos_radius (δ := δ) hN1).2.1
    obtain ⟨M, hM, hM'⟩ := pc_M_exists hε hτ (by linarith [pc_eps_le_tau hδ' hN1])
    obtain ⟨g1c, g1r, g1b, g1s⟩ := pc_g_near hχ' hδ.le hN1
    obtain ⟨g2c, g2r, g2b, g2s⟩ := pc_g_middle hχ' hδ.le hN1
    obtain ⟨P1, hP1, hp1⟩ := pc_family hχ' hδ' hσ hσ' hN1 g1c g1r g1b g1s M hM hM'
    obtain ⟨P2, hP2, hp2⟩ := pc_family hχ' hδ' hσ hσ' hN1 g2c g2r g2b g2s M hM hM'
    exact ⟨M, P1, P2, fun x => hP1 x, fun x => by rw [mid_eq]; exact hP2 x, hp1, hp2, hM, hM'⟩
  have hK1 : ∀ N : ℕ, 2 ≤ N → Continuous (nearForce χ δ σ N) ∧
      (∀ x, nearForce χ δ σ N (-x) = -nearForce χ δ σ N x) ∧
      ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ x, ‖nearForce χ δ σ N x‖ ≤ Mk := by
    intro N hN
    have hN1 : 1 ≤ N := by omega
    have hε := (pc_pos_radius (δ := δ) hN1).1
    obtain ⟨gc, gr, gb, -⟩ := pc_g_near hχ' hδ.le hN1
    obtain ⟨h1, h2, h3⟩ := pc_kernel_props hε hσ hσ1 gc gr gb
    exact ⟨h1, h2, 1 / coreRadius δ N ^ 2, by positivity, h3⟩
  have hK2 : ∀ N : ℕ, 2 ≤ N → Continuous (middleForce χ δ σ N) ∧
      (∀ x, middleForce χ δ σ N (-x) = -middleForce χ δ σ N x) ∧
      ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ x, ‖middleForce χ δ σ N x‖ ≤ Mk := by
    intro N hN
    have hN1 : 1 ≤ N := by omega
    have hε := (pc_pos_radius (δ := δ) hN1).1
    obtain ⟨gc, gr, gb, -⟩ := pc_g_middle hχ' hδ.le hN1
    obtain ⟨h1, h2, h3⟩ := pc_kernel_props hε hσ hσ1 gc gr gb
    have e : middleForce χ δ σ N = fun x => (χ (‖x‖ / avgTau δ N) - χ (‖x‖ / radiusR δ N)) •
        coreForce (coreRadius δ N) σ x := funext (mid_eq N)
    rw [e]
    exact ⟨h1, h2, 1 / coreRadius δ N ^ 2, by positivity, h3⟩
  obtain ⟨-, -, N₀, H⟩ := pc_core (T := T) (C := Cdata) (c := cdata) hδ hδ' ha hp
    (nearForce χ δ σ) (middleForce χ δ σ) hK1 hK2 hpc
  refine ⟨δ / 200, div_pos hδ (by norm_num), N₀, fun f hf φ hφ N hN hN2 t ht => ?_⟩
  have ht' : t ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  obtain ⟨hw, G, hGm, hGμ, hG⟩ := H f hf φ hφ.1 hφ.2 N hN hN2 t ht
  refine ⟨hw, G, ?_, fun Z hZ K hK => ?_⟩
  · unfold SampleGood
    refine ⟨hGm, ?_⟩
    rw [(markLaw_facts hf t ht').2 N]
    exact hGμ
  · obtain ⟨a, b, c, d⟩ := hG Z hZ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hK
    rcases hK with rfl | rfl
    · exact ⟨a, b⟩
    · exact ⟨c, d⟩

end RepulsiveChaos
