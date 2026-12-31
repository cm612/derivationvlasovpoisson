module

public import RieszChaos.ProofsB.SignCore.Sgq4
public import RieszChaos.ProofsB.SignCore.Sgq5
public import RieszChaos.ProofsB.SignCore.Sgq7
public import RieszChaos.ProofsB.SignCore.Sgq9A

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {M : ℕ} {U O : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {β : P → ℝ}
  {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ} {l : P → (ι × κ → ℝ) → ℝ}

/-- Q9. The abstract signed cancellation. The amplitude is the cut-off `ψ`, equal to 1 on the
open set `O ⊆ U`, times the factors `Δ e`. On `O` the price of the partitions is paid;
on the rest of the support of `ψ` only a bounded factor. -/
theorem sgq_master (w : SgqWeight U W) (hβ : ∀ p, 0 ≤ β p ∧ β p ≤ 1)
    (hW : ∀ p, ∀ x ∈ U p, ∀ E, W p E x ≤ 1)
    (d : SgqData M U W β A l) {Δ : ι → P → (ι × κ → ℝ) → ℝ} (hΔ : SgqFactor M U W β Δ)
    {Y : P → (ι × κ → ℝ) → (ι × κ → ℝ)} (hY : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (Y p) (U p))
    (hA : ∀ p, ∀ x ∈ U p, ∀ i j, A p x i j = sgqPd j (fun y => Y p y i) x)
    (hl : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (l p) (U p))
    (es : List (ι × κ)) (hnd : (es.map Prod.fst).Nodup) (hall : ∀ e, e ∈ es.map Prod.fst)
    (hM : es.length + 2 ≤ M) {ψ : P → (ι × κ → ℝ) → ℝ}
    (hψ : SgqCl U (fun _ _ _ => 1) (fun _ => 1) M Finset.univ ψ)
    (hc : ∀ p, HasCompactSupport (ψ p)) (hs : ∀ p, tsupport (ψ p) ⊆ U p)
    (hO : ∀ p, IsOpen (O p)) (hOU : ∀ p, O p ⊆ U p) (h1 : ∀ p, ∀ x ∈ O p, ψ p x = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ g : (ι × κ → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) g →
      ENNReal.ofReal |∫ x, (es.foldr sgqPd g) (Y p x) * (ψ p x * ∏ e, Δ e p x)
          * Real.exp (l p x)| ≤
        ENNReal.ofReal C * ((∫⁻ x in O p, ENNReal.ofReal (|g (Y p x)|
            * sgqPrice (fun E => W p E x) (β p) * Real.exp (l p x)))
          + ∫⁻ x in tsupport (ψ p) \ O p, ENNReal.ofReal (|g (Y p x)| * Real.exp (l p x))) := by
  have hU := w.isOpen
  obtain ⟨C₁, hC₁0, hC₁⟩ := sgq_account w d hΔ es hnd hall hM
  have hψ₀ : SgqCl U (fun _ _ _ => 1) (fun _ => 1) es.length Finset.univ ψ :=
    sgq9_lower es.length M (by omega) hψ
  have hΔ₀ : ∀ e, SgqCl U (fun _ _ _ => 1) (fun _ => 1) es.length Finset.univ (Δ e) :=
    fun e => sgq9_conv (fun _ => zero_le_one) hW es.length {e} Finset.univ (Δ e)
      (hΔ.cls es.length (by omega) e)
  have hφ₀ : SgqCl U (fun _ _ _ => 1) (fun _ => 1) es.length Finset.univ
      (fun p x => ψ p x * ∏ e, Δ e p x) := sgq9_prod hU hψ₀ hΔ₀ Finset.univ
  obtain ⟨C₂, hC₂0, hC₂⟩ := sgq_crude w d es hM hφ₀
  refine ⟨max C₁ C₂, le_trans hC₁0 (le_max_left _ _), fun p g hg => ?_⟩
  have hφsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ψ p x * ∏ e, Δ e p x) (U p) :=
    sgq9_smooth hφ₀ p
  have hφc : HasCompactSupport (fun x => ψ p x * ∏ e, Δ e p x) :=
    HasCompactSupport.mul_right (f' := fun x => ∏ e, Δ e p x) (hc p)
  have hφs : tsupport (fun x => ψ p x * ∏ e, Δ e p x) ⊆ U p :=
    tsupport_mul_subset_left.trans (hs p)
  have hI : ∫ x, (es.foldr sgqPd g) (Y p x) * (ψ p x * ∏ e, Δ e p x) * Real.exp (l p x)
      = ∫ x, g (Y p x) * sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x
          * Real.exp (l p x) :=
    sgq_ibp (hU p) (hY p) (hA p) (d.det p) (hl p) es hg hφsm hφc hφs
  have hsub : tsupport (sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y))
      ⊆ tsupport (ψ p) :=
    (sgq9_supp (hU p) (hY p) (hA p) (d.det p) (hl p) es hφsm hφc hφs).trans
      tsupport_mul_subset_left
  have hPnn : ∀ x, 0 ≤ sgqPrice (fun E => W p E x) (β p) := fun x =>
    sgq9_price_nonneg (fun E => w.nonneg p E x) (hβ p).1
  have hexp : ∀ x, 0 ≤ Real.exp (l p x) := fun x => (Real.exp_pos _).le
  rw [hI]
  have hT : tsupport (ψ p) ⊆ O p ∪ (tsupport (ψ p) \ O p) := fun x hx => by
    by_cases h : x ∈ O p
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have hTm : MeasurableSet (tsupport (ψ p) \ O p) :=
    (isClosed_tsupport _).measurableSet.diff (hO p).measurableSet
  have hsupp : Function.support (fun x => ENNReal.ofReal |g (Y p x)
      * sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x * Real.exp (l p x)|)
      ⊆ tsupport (ψ p) := by
    intro x hx
    by_contra hT'
    have hS0 : sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x = 0 := by
      by_contra hne
      exact hT' (hsub (subset_tsupport _ hne))
    exact (Function.mem_support.mp hx) (by simp only [hS0, mul_zero, zero_mul, abs_zero,
      ENNReal.ofReal_zero])
  have hmain : ENNReal.ofReal |∫ x, g (Y p x)
      * sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x * Real.exp (l p x)|
      ≤ ∫⁻ x, ENNReal.ofReal |g (Y p x)
      * sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x * Real.exp (l p x)| := by
    have h0 := eNorm_integral_le_lintegral_eNorm (μ := MeasureTheory.volume)
      (fun x => g (Y p x) * sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x
        * Real.exp (l p x))
    simpa only [Real.eNorm_eq_ofReal_abs] using h0
  have hO1 : ∀ x ∈ O p, ENNReal.ofReal |g (Y p x)
      * sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x * Real.exp (l p x)|
      ≤ ENNReal.ofReal (max C₁ C₂) * ENNReal.ofReal (|g (Y p x)|
          * sgqPrice (fun E => W p E x) (β p) * Real.exp (l p x)) := by
    intro x hx
    have hSloc : sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x
        = sgqAdjs (A p) (l p) es (fun y => ∏ e, Δ e p y) x :=
      sgq9_adjs_congr (A p) (l p) (hO p) es (fun y hy => by simp only [h1 p y hy, one_mul]) hx
    have hS1 : |sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x|
        ≤ C₁ * sgqPrice (fun E => W p E x) (β p) := by
      rw [hSloc]
      exact hC₁ p x (hOU p hx)
    exact sgq9_bd (hexp x) (hPnn x) hS1 (le_max_left _ _) (le_trans hC₁0 (le_max_left _ _))
  have hO2 : ∀ x ∈ tsupport (ψ p) \ O p, ENNReal.ofReal |g (Y p x)
      * sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x * Real.exp (l p x)|
      ≤ ENNReal.ofReal (max C₁ C₂) * ENNReal.ofReal (|g (Y p x)| * Real.exp (l p x)) := by
    intro x hx
    have hxU : x ∈ U p := hs p hx.1
    have hS2 : |sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x| ≤ C₂ * 1 := by
      rw [mul_one]
      exact hC₂ p x hxU
    have h2 := sgq9_bd (g := g (Y p x)) (hexp x) (zero_le_one : (0:ℝ) ≤ 1) hS2 (le_max_right _ _)
      (le_trans hC₁0 (le_max_left _ _))
    rwa [mul_one] at h2
  calc ENNReal.ofReal |∫ x, g (Y p x)
        * sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x * Real.exp (l p x)|
      ≤ ∫⁻ x, ENNReal.ofReal |g (Y p x)
        * sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x * Real.exp (l p x)| := hmain
    _ = ∫⁻ x in tsupport (ψ p), ENNReal.ofReal |g (Y p x)
        * sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x * Real.exp (l p x)| :=
        (setLIntegral_eq_of_support_subset hsupp).symm
    _ ≤ ∫⁻ x in O p ∪ (tsupport (ψ p) \ O p), ENNReal.ofReal |g (Y p x)
        * sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x * Real.exp (l p x)| :=
        lintegral_mono_set hT
    _ ≤ (∫⁻ x in O p, ENNReal.ofReal |g (Y p x)
        * sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x * Real.exp (l p x)|)
        + ∫⁻ x in tsupport (ψ p) \ O p, ENNReal.ofReal |g (Y p x)
        * sgqAdjs (A p) (l p) es (fun y => ψ p y * ∏ e, Δ e p y) x * Real.exp (l p x)| :=
        lintegral_union_le _ _ _
    _ ≤ (∫⁻ x in O p, ENNReal.ofReal (max C₁ C₂) * ENNReal.ofReal (|g (Y p x)|
          * sgqPrice (fun E => W p E x) (β p) * Real.exp (l p x)))
        + ∫⁻ x in tsupport (ψ p) \ O p, ENNReal.ofReal (max C₁ C₂)
          * ENNReal.ofReal (|g (Y p x)| * Real.exp (l p x)) :=
        add_le_add (setLIntegral_mono' (μ := MeasureTheory.volume) (hO p).measurableSet hO1)
          (setLIntegral_mono' (μ := MeasureTheory.volume) hTm hO2)
    _ = ENNReal.ofReal (max C₁ C₂) * ((∫⁻ x in O p, ENNReal.ofReal (|g (Y p x)|
          * sgqPrice (fun E => W p E x) (β p) * Real.exp (l p x)))
        + ∫⁻ x in tsupport (ψ p) \ O p, ENNReal.ofReal (|g (Y p x)| * Real.exp (l p x))) := by
        rw [mul_add, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end RieszChaos.ProofsB
