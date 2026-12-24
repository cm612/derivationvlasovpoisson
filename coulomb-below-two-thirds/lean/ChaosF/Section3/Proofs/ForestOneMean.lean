module

public import ChaosF.Section3.Proofs.ForestAdd
public import ChaosF.Section3.Proofs.TreeEnum

/-! # Union bound over tree events (`fo_mean`) and the tree witness (`fo_mem`) -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- one addition: a tree with a member of launch velocity near v and a member which visits the list -/
def fo_E (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N : ℕ) (K g : ℝ) (σ : Finset VisitTest)
    (V : Finset Pos) (n : ℕ) : Set (Fin (n + 1) → Phase) :=
  {y | (∃ p : Fin n → Fin (n + 1), (∀ u, (p u).val < u.val + 1) ∧
      ∀ u : Fin n, Linked φ N t₀ (y (p u)) (y u.succ)) ∧
    (∃ i, ∃ v ∈ V, ‖(y i).2 - v‖ ≤ K * sc (-(v1 g) * eP) N) ∧
    ∃ j, ∃ τ ∈ σ, ∃ u, τ.Hit φ t₀ K u (y j)}

theorem fo_mean : ∃ κ : ℝ, 0 < κ ∧ ∀ (T pad Cf cf K K₁ : ℝ), 0 < K → 0 < K₁ → ∀ m' m₀ : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t₀ ∈ Icc 0 T, ∀ β : ℝ, BetaRange β → ∀ g ∈ Icc cStar EStar, ∀ U₂ k Λ : ℝ,
      0 < U₂ → 0 ≤ k → 0 ≤ Λ → ∀ σ : Finset VisitTest,
      (∀ τ ∈ σ, FoTest φ t₀ N m' g K₁ U₂ τ) → (σ.card : ℝ) ≤ forestListSize β N k g U₂ Λ →
      ∀ V : Finset Pos, ∀ n < m₀,
        (N : ℝ≥0∞) ^ (n + 1) * (Measure.pi fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
          (fo_E φ t₀ N K g σ V n) ≤
        ENNReal.ofReal (C * V.card * Λ * (k / likelihoodScale N) * sc ((2 * cStar - g - κ) * eP) N) := by
  obtain ⟨κ, hκ, hadd⟩ := fo_add
  refine ⟨κ, hκ, fun T pad Cf cf K K₁ hK hK₁ m' m₀ => ?_⟩
  obtain ⟨C, hC, N₀, hN₀⟩ := hadd T pad Cf cf K K₁ hK hK₁ m' m₀
  refine ⟨C * (((m₀ + 1) ^ (m₀ + 4) : ℕ) : ℝ), mul_pos hC (by positivity), N₀,
    fun f hf φ hφ N hN hN2 t₀ ht β hβ g hg U₂ k Λ hU₂ hk hΛ σ hσ hcard V n hn => ?_⟩
  set μ : Measure (Fin (n + 1) → Phase) := Measure.pi fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀
    with hμ
  set P : Finset (Fin n → Fin (n + 1)) := Finset.univ.filter (fun p => ∀ u : Fin n, (p u).val < u.val + 1)
    with hP
  set I : Finset ((Fin n → Fin (n + 1)) × ((Fin (n + 1) × Fin (n + 1)) × Pos)) :=
    P ×ˢ ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))) ×ˢ V) with hI
  let A : (Fin n → Fin (n + 1)) × ((Fin (n + 1) × Fin (n + 1)) × Pos) → Set (Fin (n + 1) → Phase) :=
    fun x => {y | ∀ u : Fin n, Linked φ N t₀ (y (x.1 u)) (y u.succ)} ∩
      {y | ‖(y x.2.1.1).2 - x.2.2‖ ≤ K * sc (-(v1 g) * eP) N ∧
        ∃ τ ∈ σ, ∃ u, τ.Hit φ t₀ K u (y x.2.1.2)}
  have hsub : fo_E φ t₀ N K g σ V n ⊆ ⋃ x ∈ I, A x := by
    intro y hy
    simp only [fo_E, Set.mem_setOf_eq] at hy
    obtain ⟨⟨p, hp, hlink⟩, ⟨i, v, hv, hd⟩, ⟨j, τ, hτ, u, hh⟩⟩ := hy
    refine Set.mem_iUnion₂.2 ⟨(p, ((i, j), v)), ?_, ⟨hlink, hd, τ, hτ, u, hh⟩⟩
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩,
      Finset.mem_product.2 ⟨Finset.mem_univ _, hv⟩⟩
  have hunion : μ (fo_E φ t₀ N K g σ V n) ≤ ∑ x ∈ I, μ (A x) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le (μ := μ) I A)
  have hterm : ∀ x ∈ I, (N : ℝ≥0∞) ^ (n + 1) * μ (A x) ≤
      ENNReal.ofReal (C * Λ * (k / likelihoodScale N) * sc ((2 * cStar - g - κ) * eP) N) := by
    intro x hx
    obtain ⟨hp, -⟩ := Finset.mem_product.1 hx
    have hpP : ∀ u : Fin n, (x.1 u).val < u.val + 1 := (Finset.mem_filter.1 hp).2
    exact hN₀ f hf φ hφ N hN hN2 t₀ ht β hβ n hn x.1 hpP x.2.1.1 x.2.1.2 g hg U₂ k Λ hU₂ hk hΛ
      σ hσ hcard x.2.2
  have hN0 : 0 < N := by omega
  have hL : 0 < likelihoodScale N := by
    unfold likelihoodScale; exact Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hs0 : 0 ≤ sc ((2 * cStar - g - κ) * eP) N := by
    unfold sc; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hX0 : 0 ≤ C * Λ * (k / likelihoodScale N) * sc ((2 * cStar - g - κ) * eP) N :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le hΛ) (div_nonneg hk hL.le)) hs0
  -- counting the index set
  have hPc : P.card ≤ (n + 1) ^ n := by
    calc P.card ≤ (Finset.univ : Finset (Fin n → Fin (n + 1))).card := Finset.card_filter_le _ _
      _ = (n + 1) ^ n := by simp [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hIc : I.card ≤ (m₀ + 1) ^ (m₀ + 4) * V.card := by
    rw [hI, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
    calc P.card * ((n + 1) * (n + 1) * V.card) = P.card * ((n + 1) * (n + 1)) * V.card := by ring
      _ ≤ (n + 1) ^ n * ((n + 1) * (n + 1)) * V.card := by gcongr
      _ = (n + 1) ^ (n + 2) * V.card := by ring
      _ ≤ (m₀ + 1) ^ (m₀ + 4) * V.card :=
        Nat.mul_le_mul_right _ (le_trans (Nat.pow_le_pow_left (by omega) _)
          (Nat.pow_le_pow_right (by omega) (by omega)))
  have hIcR : (I.card : ℝ) ≤ (((m₀ + 1) ^ (m₀ + 4) : ℕ) : ℝ) * V.card := by
    exact_mod_cast hIc
  have hreal : (I.card : ℝ) * (C * Λ * (k / likelihoodScale N) * sc ((2 * cStar - g - κ) * eP) N)
      ≤ C * (((m₀ + 1) ^ (m₀ + 4) : ℕ) : ℝ) * V.card * Λ * (k / likelihoodScale N)
        * sc ((2 * cStar - g - κ) * eP) N := by
    calc (I.card : ℝ) * (C * Λ * (k / likelihoodScale N) * sc ((2 * cStar - g - κ) * eP) N)
        ≤ (((m₀ + 1) ^ (m₀ + 4) : ℕ) : ℝ) * V.card *
          (C * Λ * (k / likelihoodScale N) * sc ((2 * cStar - g - κ) * eP) N) :=
          mul_le_mul_of_nonneg_right hIcR hX0
      _ = C * (((m₀ + 1) ^ (m₀ + 4) : ℕ) : ℝ) * V.card * Λ * (k / likelihoodScale N)
        * sc ((2 * cStar - g - κ) * eP) N := by ring
  calc (N : ℝ≥0∞) ^ (n + 1) * μ (fo_E φ t₀ N K g σ V n)
      ≤ (N : ℝ≥0∞) ^ (n + 1) * ∑ x ∈ I, μ (A x) := by gcongr
    _ = ∑ x ∈ I, (N : ℝ≥0∞) ^ (n + 1) * μ (A x) := Finset.mul_sum _ _ _
    _ ≤ ∑ x ∈ I, ENNReal.ofReal (C * Λ * (k / likelihoodScale N) * sc ((2 * cStar - g - κ) * eP) N) :=
        Finset.sum_le_sum hterm
    _ = (I.card : ℝ≥0∞) * ENNReal.ofReal (C * Λ * (k / likelihoodScale N) * sc ((2 * cStar - g - κ) * eP) N) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((I.card : ℝ) * (C * Λ * (k / likelihoodScale N) * sc ((2 * cStar - g - κ) * eP) N)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (C * (((m₀ + 1) ^ (m₀ + 4) : ℕ) : ℝ) * V.card * Λ * (k / likelihoodScale N)
          * sc ((2 * cStar - g - κ) * eP) N) := ENNReal.ofReal_le_ofReal hreal

theorem fo_mem {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N m₀ : ℕ} {K g : ℝ} {v w : Pos}
    (Z : Config N) (T : Finset (Fin N)) (Lst σ : Finset VisitTest) (V : Finset Pos)
    (hT : IsTreeSet φ t₀ Z m₀ T) (hq : Qualifies φ t₀ Z g K Lst T v)
    (hdom : ∀ τ ∈ Lst, ∃ τ' ∈ σ, ∀ u z, τ.Hit φ t₀ K u z → τ'.Hit φ t₀ (K + 1) u z)
    (hw : w ∈ V) (hvw : ‖v - w‖ ≤ sc (-(v1 g) * eP) N) :
    ∃ n < m₀, ∃ t : Fin (n + 1) → Fin N, Function.Injective t ∧ Set.range t = (T : Set (Fin N)) ∧
      (fun j => Z (t j)) ∈ fo_E φ t₀ N (K + 1) g σ V n := by
  obtain ⟨hne, hcard, hc⟩ := hT
  have hpos : 0 < T.card := Finset.card_pos.mpr hne
  obtain ⟨n, hn⟩ : ∃ n, T.card = n + 1 := ⟨T.card - 1, by omega⟩
  have hnm : n < m₀ := by omega
  obtain ⟨t, hti, hrange, parent, hpar, hadj⟩ := te_enum (linkGraph φ t₀ Z) T n hn hc
  refine ⟨n, hnm, t, hti, hrange, ?_⟩
  obtain ⟨⟨j0, hj0, hv⟩, ⟨j1, hj1, τ, hτ, u, hh⟩⟩ := hq
  obtain ⟨τ', hτ', hdh⟩ := hdom τ hτ
  have hj0r : j0 ∈ Set.range t := by rw [hrange]; exact Finset.mem_coe.2 hj0
  have hj1r : j1 ∈ Set.range t := by rw [hrange]; exact Finset.mem_coe.2 hj1
  obtain ⟨i, hi⟩ := hj0r
  obtain ⟨i', hi'⟩ := hj1r
  simp only [fo_E, Set.mem_setOf_eq]
  refine ⟨⟨parent, hpar, fun u => te_linked_of_adj Z (hadj u)⟩, ⟨i, w, hw, ?_⟩,
    ⟨i', τ', hτ', u, ?_⟩⟩
  · show ‖(Z (t i)).2 - w‖ ≤ (K + 1) * sc (-(v1 g) * eP) N
    rw [hi]
    have tri : ‖(Z j0).2 - w‖ ≤ ‖(Z j0).2 - v‖ + ‖v - w‖ := by
      calc ‖(Z j0).2 - w‖ = ‖((Z j0).2 - v) + (v - w)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  · show τ'.Hit φ t₀ (K + 1) u (Z (t i'))
    rw [hi']
    exact hdh u (Z j1) hh

end ChaosF.Proofs
