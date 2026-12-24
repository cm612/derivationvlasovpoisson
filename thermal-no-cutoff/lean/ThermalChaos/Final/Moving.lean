module
public import ThermalChaos.Final.MovingHelpers

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set PathsProofs
open scoped ENNReal

theorem moving_npow {N : ℕ} (hN : 2≤N) {α α₀ : ℝ} (hα : α≤α₀) :
    (N:ℝ)^(-α₀)≤(N:ℝ)^(-α) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1≤N)) (by linarith)

theorem moving_attraction_mono (g : Geometry) (β T C C₀ α α₀ : ℝ)
    (ρ : Position g→ℝ) (N : ℕ) (hN : 2≤N) (hC : 0<C) (hCC : C₀≤C) (hα : α≤α₀)
    (h : AttractionConclusion g β T C₀ α₀ ρ N) : AttractionConclusion g β T C α ρ N := by
  obtain ⟨G,hG,hs,hl,hp,hm,hkl,htv⟩ := h
  have hn := moving_npow hN hα
  refine ⟨G,hG,hs,hl,hp,hm.trans (ENNReal.ofReal_le_ofReal ?_),?_,?_⟩
  · calc C₀*(N:ℝ)^(-α₀) ≤ C*(N:ℝ)^(-α₀) := mul_le_mul_of_nonneg_right hCC (by positivity)
      _ ≤ C*(N:ℝ)^(-α) := mul_le_mul_of_nonneg_left hn hC.le
  · intro t ht; exact (hkl t ht).trans (ENNReal.ofReal_le_ofReal hCC)
  · intro k hk1 hk t ht
    refine (htv k hk1 hk t ht).trans ?_
    calc C₀*(Real.sqrt ((k:ℝ)/N)+(N:ℝ)^(-α₀)) ≤ C*(Real.sqrt ((k:ℝ)/N)+(N:ℝ)^(-α₀)) :=
          mul_le_mul_of_nonneg_right hCC (by positivity)
      _ ≤ C*(Real.sqrt ((k:ℝ)/N)+(N:ℝ)^(-α)) := mul_le_mul_of_nonneg_left (add_le_add_right hn _) hC.le

theorem moving_paths_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β T C C₀ α α₀ : ℝ)
    (hT : 0<T) (hC : 0<C) (hC₀ : 0<C₀) (hα : 0<α) (hCC : C₀≤C)
    (hCC' : C₀*(3/2:ℝ)^α₀≤C) (hαα : α≤α₀) (ρ : Position g→ℝ)
    (a a' : ℝ→Pos) (ha : MotionProfile g a a') (N₀ N₁ : ℕ) (hN₀ : N₁≤N₀)
    (hPath : ∀ N≥N₁, 2≤N → initialLaw g β ρ N {Z|pathBad g s ρ T C₀ Z}≤
      ENNReal.ofReal (C₀*(N:ℝ)^(-α₀)))
    (hOther : ∀ N : ℕ, 2≤N →
      (∀ δ : ℝ, 0<δ → δ≤1 → initialLaw g β ρ N {Z|closeBad g s T (δ/N) Z}≤
        ENNReal.ofReal (C₀*(δ+(N:ℝ)⁻¹)^α₀)) ∧
      ∀ (i : Fin N) (b : ℝ), 0<b → initialLaw g β ρ N {Z|taggedBad g s i T b Z}≤
        ENNReal.ofReal (C₀*((N:ℝ)*b^2+(N:ℝ)^(-α₀)))) :
    (∀ N≥N₀, 2≤N → initialLaw g β ρ N {Z | ¬survives g s T (shiftConfig g (a 0) (a' 0) Z) ∨
      movingPathError g s ρ a a' T Z > C*(N:ℝ)^(-1/3:ℝ)}≤ENNReal.ofReal (C*(N:ℝ)^(-α))) ∧
    ∀ N : ℕ, 2≤N →
      (∀ δ : ℝ, 0<δ → δ≤1 → movingInitial g β ρ N a a' {Z|closeBad g s T (δ/N) Z}≤
        ENNReal.ofReal (C*(δ+(N:ℝ)⁻¹)^α)) ∧
      ∀ (i : Fin N) (b : ℝ), 0<b → movingInitial g β ρ N a a' {Z|taggedBad g s i T b Z}≤
        ENNReal.ofReal (C*((N:ℝ)*b^2+(N:ℝ)^(-α))) := by
  constructor
  · intro N hN hN2
    refine (measure_mono ?_).trans ((hPath N (hN₀.trans hN) hN2).trans (ENNReal.ofReal_le_ofReal ?_))
    · intro Z hZ
      by_cases hs : survives g s T Z
      · have hs' := (motion_survives_iff g hg s a a' ha Z T).mpr hs
        have he := (moving_path_invariance_proof g hg s ρ a a' ha N hN2 T hT Z hs).1
        rcases hZ with hn|hh
        · exact (hn hs').elim
        · right
          rw [he] at hh
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCC (by positivity)) hh
      · exact Or.inl hs
    · calc C₀*(N:ℝ)^(-α₀) ≤ C*(N:ℝ)^(-α₀) := mul_le_mul_of_nonneg_right hCC (by positivity)
        _ ≤ C*(N:ℝ)^(-α) := mul_le_mul_of_nonneg_left (moving_npow hN2 hαα) hC.le
  · intro N hN
    let e := motionConfigEquiv g N (a 0) (a' 0)
    obtain ⟨hc,ht⟩ := hOther N hN
    constructor
    · intro δ hδ hδ1
      have he : e ⁻¹' {Z|closeBad g s T (δ/N) Z}={Z|closeBad g s T (δ/N) Z} := by
        ext Z
        exact motion_closeBad_iff g hg s a a' ha N hN T hT Z _
      change (initialLaw g β ρ N).map e _ ≤ _
      rw [e.map_apply,he]
      refine (hc δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal ?_)
      have hx0 : 0≤δ+(N:ℝ)⁻¹ := by positivity
      have hinv : (N:ℝ)⁻¹≤1/2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
      have hx1 : δ+(N:ℝ)⁻¹≤3/2 := by linarith
      have hs : (δ+(N:ℝ)⁻¹)^α₀=(δ+(N:ℝ)⁻¹)^α*(δ+(N:ℝ)⁻¹)^(α₀-α) := by
        rw [←Real.rpow_add' hx0 (by linarith)]; congr 1;ring
      have hb : (δ+(N:ℝ)⁻¹)^(α₀-α)≤(3/2:ℝ)^α₀ :=
        (Real.rpow_le_rpow hx0 hx1 (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      calc C₀*(δ+(N:ℝ)⁻¹)^α₀ = C₀*((δ+(N:ℝ)⁻¹)^α*(δ+(N:ℝ)⁻¹)^(α₀-α)) := by rw [hs]
        _ ≤ C₀*((δ+(N:ℝ)⁻¹)^α*(3/2:ℝ)^α₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx0 _)) hC₀.le
        _ = (C₀*(3/2:ℝ)^α₀)*(δ+(N:ℝ)⁻¹)^α := by ring
        _ ≤ C*(δ+(N:ℝ)⁻¹)^α := mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg hx0 _)
    · intro i b hb
      have he : e ⁻¹' {Z|taggedBad g s i T b Z}={Z|taggedBad g s i T b Z} := by
        ext Z
        exact motion_taggedBad_iff g hg s a a' ha N hN T hT Z i b
      change (initialLaw g β ρ N).map e _ ≤ _
      rw [e.map_apply,he]
      refine (ht i b hb).trans (ENNReal.ofReal_le_ofReal ?_)
      calc C₀*((N:ℝ)*b^2+(N:ℝ)^(-α₀)) ≤ C*((N:ℝ)*b^2+(N:ℝ)^(-α₀)) :=
          mul_le_mul_of_nonneg_right hCC (by positivity)
        _ ≤ C*((N:ℝ)*b^2+(N:ℝ)^(-α)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right (moving_npow hN hαα) _) hC.le

theorem moving_claim_of (hA : AttractionClaim) (hR : RepulsionClaim) (hP : PathsClaim) : MotionClaim := by
  intro g hg β Cρ T hβ hCρ hT
  obtain ⟨Ca,αa,hCa,hαa,Na,ha₀⟩ := hA g hg β Cρ T hβ hCρ hT
  obtain ⟨Cr,hCr,hr⟩ := hR g hg β Cρ hβ hCρ
  obtain ⟨Cp,αp,hCp,hαp,Np,hp⟩ := hP g hg .attract β Cρ T hβ hCρ hT
  obtain ⟨Cq,αq,hCq,hαq,Nq,hq⟩ := hP g hg .repel β Cρ T hβ hCρ hT
  let C := Ca+Cr+Cp+Cq+Cp*(3/2:ℝ)^αp+Cq*(3/2:ℝ)^αq
  let α := min αa (min αp αq)
  let N₀ := max Na (max Np Nq)
  have hCp' : 0<Cp*(3/2:ℝ)^αp := by positivity
  have hCq' : 0<Cq*(3/2:ℝ)^αq := by positivity
  have hC : 0<C := by dsimp [C]; linarith
  have hα : 0<α := lt_min hαa (lt_min hαp hαq)
  have hαp' : α≤αp := (min_le_right _ _).trans (min_le_left _ _)
  have hαq' : α≤αq := (min_le_right _ _).trans (min_le_right _ _)
  have hCaC : Ca≤C := by dsimp [C];linarith
  have hCrC : Cr≤C := by dsimp [C];linarith
  have hCpC : Cp≤C := by dsimp [C];linarith
  have hCqC : Cq≤C := by dsimp [C];linarith
  have hCpC' : Cp*(3/2:ℝ)^αp≤C := by dsimp [C];linarith
  have hCqC' : Cq*(3/2:ℝ)^αq≤C := by dsimp [C];linarith
  refine ⟨C,α,hC,hα,N₀,fun a a' ha=> ⟨?_,?_,?_⟩⟩
  · intro ρ hρ N hN hN2
    apply moving_attraction_of g hg β Cρ T C α hβ hCρ hT ρ hρ a a' ha N hN2
    exact moving_attraction_mono g β T C Ca α αa ρ N hN2 hC hCaC (min_le_left _ _)
      (ha₀ ρ hρ N ((le_max_left _ _).trans hN) hN2)
  · intro ρ hρ N hN t ht
    obtain ⟨_,hkl,htv⟩ := hr ρ hρ N hN
    obtain ⟨_,hKL,hTV⟩ := moving_laws_proof g hg .repel β Cρ hβ hCρ ρ hρ a a' ha N hN t ht
    constructor
    · rw [hKL];exact (hkl t ht).trans (ENNReal.ofReal_le_ofReal hCrC)
    · intro k hk1 hk
      rw [hTV k hk]
      exact (htv k hk1 hk t ht).trans (mul_le_mul_of_nonneg_right hCrC (Real.sqrt_nonneg _))
  · intro s ρ hρ
    cases s with
    | attract =>
      exact moving_paths_of g hg .attract β T C Cp α αp hT hC hCp hα hCpC hCpC' hαp' ρ a a' ha
        N₀ Np ((le_max_left _ _).trans (le_max_right _ _)) (hp ρ hρ).1 (hp ρ hρ).2
    | repel =>
      exact moving_paths_of g hg .repel β T C Cq α αq hT hC hCq hα hCqC hCqC' hαq' ρ a a' ha
        N₀ Nq ((le_max_right _ _).trans (le_max_right _ _)) (hq ρ hρ).1 (hq ρ hρ).2

theorem moving_claim : MotionClaim :=
  moving_claim_of attraction_of_lemmas repulsive_entropy_of_lemmas paths_of_lemmas

end ThermalChaos
