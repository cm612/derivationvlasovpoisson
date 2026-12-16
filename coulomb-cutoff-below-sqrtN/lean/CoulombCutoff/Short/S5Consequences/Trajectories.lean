module

public import CoulombCutoff.Short.S5Consequences.ForceDefect
public import CoulombCutoff.Short.S5Consequences.Gronwall
public import CoulombCutoff.Short.S5Consequences.Encounters

/-!
# Remark 5: trajectories

Realises Remark 5 "Trajectories" of rev4 (L755-766, R4.5.1; node A.S5.2): with
`Z̄_i(t) = φ_{t,0}(Z_i(0))` the Vlasov characteristic started from the same initial point,
* `E ∑_i |ΔF_i|² ≲ 1/ε` (`E_forceDefect_sq_le`, A.S5.3),
* `E sup_{t ≤ T} |Z_1(t) - Z̄_1(t)|² ≲_T ∫_0^T E|ΔF_1|² dt ≲_T 1/(N ε)` (A.S5.3, A.S5.4:
  Gronwall and exchangeability),
* "coupling equal labels gives propagation of chaos on path space".

Lean form (`TrajectoryStatement`, `trajectory_error_holds`): three clauses with one constant `C`
depending only on `ω, T, c, M, B`:
1. the force defect bound at each `t ∈ [0, T]`;
2. the sup bound for *every* label `i` (the paper writes `Z_1`; exchangeability gives all labels,
   and the statement for all labels is what the proof yields);
3. the path-space chaos sentence read as the statement it implies: the coupling of the law of the
   first `k` trajectories (`trajectoryLaw`) and the law of `k` independent characteristics
   (`characteristicLaw`, i.i.d. initial points `f_in dz`), namely the pair
   `((Z_i)_{i<k}, (Z̄_i)_{i<k})` under the initial law, has expected path-space squared distance
   `E sup_{t≤T} ∑_{i<k} d(Z_i(t), Z̄_i(t))² ≤ C k/(N ε)`. The statement asserts the existence of
   a probability coupling with the two marginals (the explicit coupling is the one above).
Differs from the paper: the chaos assertion is only a sentence there (nothing displayed); `|Z|²` is
`phaseDist²`; expectations are `lintegral`s (`ENNReal`), no measurability claimed; `N ≥ 2` with
enlarged constants (D6); `φ` is any characteristic of `f` (unique, A.I4.1).

Helpers: `particleForce_comp_perm`, `forceDefect_comp_perm`, `lintegral_flow_label_le`
(exchangeability of label functionals), `pi_map_castLE` (marginal of a product measure).

Main declarations: `trajectoryLaw`, `characteristicLaw`, `pathSqDist`, `TrajectoryStatement`,
`trajectory_error_holds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Law on path space of the first `k` interacting trajectories `(t ↦ Z_i(t))_{i<k}`, `Z(0)`
distributed as `(f_in dz)^{⊗N}` (R4.5.1; A.S5.2). -/
noncomputable def trajectoryLaw {N : ℕ} (Φ : ℝ → Config N → Config N) (fin : Phase → ℝ) (k : ℕ)
    (h : k ≤ N) : Measure (Fin k → ℝ → Phase) :=
  (initialLaw fin N).map (fun Z₀ i t => Φ t Z₀ (Fin.castLE h i))

/-- Law on path space of `k` independent Vlasov characteristics `t ↦ φ_{t,0}(Y_i)` started from
i.i.d. points `Y_i ~ f_in dz` (R4.5.1; A.S5.2). -/
noncomputable def characteristicLaw (φ : ℝ → ℝ → Phase → Phase) (fin : Phase → ℝ) (k : ℕ) :
    Measure (Fin k → ℝ → Phase) :=
  (Measure.pi (fun _ : Fin k => initialMeasure fin)).map (fun Y i t => φ t 0 (Y i))

/-- Squared path-space distance on `[0, T]`: `sup_{t ≤ T} ∑_{i<k} d(γ_i(t), γ'_i(t))²`
(`ENNReal`-valued; R4.5.1; A.S5.2). -/
noncomputable def pathSqDist {k : ℕ} (T : ℝ) (γ γ' : Fin k → ℝ → Phase) : ENNReal :=
  ⨆ t ∈ Set.Icc (0 : ℝ) T, ENNReal.ofReal (∑ i, phaseDist (γ i t) (γ' i t) ^ 2)

/-- **Remark 5** (rev4 L755-766; R4.5.1; A.S5.2), clause by clause (see the module docstring). -/
def TrajectoryStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ C : ℝ,
    ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin → ∀ φ : ℝ → ℝ → Phase → Phase,
      IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
        IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          ∫⁻ Z₀, ENNReal.ofReal (∑ i, ‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2) ∂(initialLaw fin N) ≤
            ENNReal.ofReal (C * (shortCutoff N)⁻¹)) ∧
        (∀ i : Fin N,
          ∫⁻ Z₀, ⨆ t ∈ Set.Icc (0 : ℝ) T,
              ENNReal.ofReal (phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ^ 2) ∂(initialLaw fin N) ≤
            ENNReal.ofReal (C / ((N : ℝ) * shortCutoff N))) ∧
        (∀ (k : ℕ) (h : k ≤ N), ∃ π : Measure ((Fin k → ℝ → Phase) × (Fin k → ℝ → Phase)),
          IsProbabilityMeasure π ∧ π.map Prod.fst = trajectoryLaw Φ fin k h ∧
          π.map Prod.snd = characteristicLaw φ fin k ∧
          ∫⁻ γ, pathSqDist T γ.1 γ.2 ∂π ≤
            ENNReal.ofReal (C * k / ((N : ℝ) * shortCutoff N)))

/-- The particle force is equivariant under relabelling (A.I6.10). -/
lemma particleForce_comp_perm {N : ℕ} (Kε : Pos → Pos) (σ : Equiv.Perm (Fin N)) (Z : Config N)
    (i : Fin N) : particleForce Kε (fun k => Z (σ k)) i = particleForce Kε Z (σ i) := by
  have := congrArg Prod.snd (congrFun (particleField_comp_perm Kε σ Z) i)
  simpa only [particleField] using this

/-- The force defect is equivariant under relabelling (A.I6.10). -/
lemma forceDefect_comp_perm (ω : ℝ) (f : ℝ → Phase → ℝ) {N : ℕ} (t : ℝ)
    (σ : Equiv.Perm (Fin N)) (Z : Config N) (i : Fin N) :
    forceDefect ω f t (fun k => Z (σ k)) i = forceDefect ω f t Z (σ i) := by
  simp only [forceDefect, particleForce_comp_perm]

/-- Exchangeability of label functionals at a fixed time (A.I6.10): if `G (Z ∘ σ) i = G Z (σ i)`
then `E G(Z(t), i) ≤ E G(Z(t), j)` (hence equality, by symmetry). -/
lemma lintegral_flow_label_le (fin : Phase → ℝ) {ω : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ)
    (t : ℝ) (G : Config N → Fin N → ENNReal)
    (hG : ∀ (σ : Equiv.Perm (Fin N)) (Z : Config N) (i : Fin N),
      G (fun k => Z (σ k)) i = G Z (σ i)) (i j : Fin N) :
    ∫⁻ Z₀, G (Φ t Z₀) i ∂initialLaw fin N ≤ ∫⁻ Z₀, G (Φ t Z₀) j ∂initialLaw fin N := by
  have hε : 0 < shortCutoff N := shortCutoff_pos hN
  obtain ⟨C₀, _, hK⟩ := isCutoffKernel_maxCutoffKernel_of_pos (ω := ω) hε
  set σ : Equiv.Perm (Fin N) := Equiv.swap i j with hσ
  have hσm : Measurable (fun (Z : Config N) k => Z (σ k)) :=
    Measurable.of_eval (fun k => measurable_pi_apply (σ k))
  have hsf : SigmaFinite (initialMeasure fin) := by
    unfold initialMeasure; infer_instance
  calc ∫⁻ Z₀, G (Φ t Z₀) i ∂initialLaw fin N
      = ∫⁻ Z₀, G (Φ t Z₀) i ∂((initialLaw fin N).map (fun (Z : Config N) k => Z (σ k))) := by
        unfold initialLaw; rw [pi_map_perm (initialMeasure fin) σ]
    _ ≤ ∫⁻ Z₀, G (Φ t (fun k => Z₀ (σ k))) i ∂initialLaw fin N :=
        lintegral_map_le (fun Z₀ => G (Φ t Z₀) i) hσm.aemeasurable
    _ = ∫⁻ Z₀, G (Φ t Z₀) j ∂initialLaw fin N := by
        refine lintegral_congr fun Z₀ => ?_
        rw [isParticleFlow_comp_perm hK hΦ σ t Z₀, hG, hσ, Equiv.swap_apply_left]

/-- The marginal of a product of probability measures on the first `k` coordinates. -/
lemma pi_map_castLE {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {k N : ℕ} (h : k ≤ N) :
    (Measure.pi (fun _ : Fin N => ν)).map (fun (Z : Fin N → α) (i : Fin k) => Z (Fin.castLE h i)) =
      Measure.pi (fun _ : Fin k => ν) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hm : Measurable (fun (Z : Fin N → α) (i : Fin k) => Z (Fin.castLE h i)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (Z : Fin N → α) (i : Fin k) => Z (Fin.castLE h i)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun j : Fin N => if hj : (j : ℕ) < k then s ⟨j, hj⟩ else Set.univ) := by
    ext Z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hZ j
      split_ifs with hj
      · have := hZ ⟨j, hj⟩
        have e : Fin.castLE h ⟨j, hj⟩ = j := Fin.ext rfl
        rwa [e] at this
      · trivial
    · intro hZ i
      have := hZ (Fin.castLE h i)
      simpa [i.isLt] using this
  rw [hpre, Measure.pi_pi]
  have hout : ∀ j ∈ (Finset.univ : Finset (Fin N)), j ∉ Finset.univ.image (Fin.castLE h) →
      ν (if hj : (j : ℕ) < k then s ⟨j, hj⟩ else Set.univ) = 1 := by
    intro j _ hj
    have hjk : ¬ (j : ℕ) < k := fun hlt =>
      hj (Finset.mem_image.2 ⟨⟨j, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hjk]
  rw [← Finset.prod_subset (Finset.subset_univ _) hout,
    Finset.prod_image (fun a _ b _ hab => Fin.castLE_injective h hab)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [i.isLt]

/-- Remark 5 holds (A.S5.2): from `E_forceDefect_sq_le` (A.S5.3), `sup_Z_sub_barZ_sq_le` (A.S5.4,
with the Lipschitz constant of `E_t` from `eq:bounds`, A.S2.1), exchangeability, and the explicit
coupling. -/
theorem trajectory_error_holds : TrajectoryStatement := by
  intro ω hω T hT c hc M B
  obtain ⟨C₁, hC₁⟩ := E_forceDefect_sq_le ω hω T hT c hc M B
  obtain ⟨c', hc', Cb, hVP⟩ := vp_bounds_holds ω hω T hT c hc M B
  obtain ⟨C₂, hC₂⟩ := sup_Z_sub_barZ_sq_le (max Cb 0) T (le_max_right _ _) hT.le
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = max C₂ 0 * max C₁ 0 * T := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC₂0 : 0 ≤ max C₂ 0 := le_max_right _ _
  have hC₃0 : 0 ≤ C₃ := by rw [hC₃]; exact mul_nonneg (mul_nonneg hC₂0 hC₁0) hT.le
  refine ⟨max C₁ 0 + C₃, ?_⟩
  intro fin hfin f hf h0 φ hφ N hN Φ hΦ
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε := shortCutoff_pos hN1
  have hNε : 0 < (N : ℝ) * shortCutoff N := mul_pos hN0 hε
  have hprob := isProbabilityMeasure_initialLaw hfin N
  have hcont := continuous_uncurry_particleFlow hΦ hN1
  -- continuity of the force defect along the flow
  have hKc : Continuous (maxCutoffKernel ω (shortCutoff N)) := by
    obtain ⟨C₀, hC₀, hK⟩ := isCutoffKernel_maxCutoffKernel_of_pos (ω := ω) hε
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (C₀ * (shortCutoff N ^ 3)⁻¹))
      fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact hK.lipschitz x y
  have hev : ∀ j : Fin N, Continuous fun Z : Config N => Z j := fun j => continuous_apply j
  have hxc : ∀ j : Fin N, Continuous fun Z : Config N => (Z j).1 := fun j =>
    continuous_fst.comp (hev j)
  have hPF : ∀ i : Fin N, Continuous fun Z : Config N =>
      particleForce (maxCutoffKernel ω (shortCutoff N)) Z i := by
    intro i
    have hs : Continuous fun Z : Config N => ∑ j ∈ Finset.univ.erase i,
        maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z j).1) :=
      continuous_finsetSum _ fun j _ => hKc.comp ((hxc i).sub (hxc j))
    exact ((continuous_const : Continuous fun _ : Config N => ((N : ℝ)⁻¹)).smul hs).congr
      fun Z => rfl
  have hfl : Continuous fun p : Config N × ℝ => Φ p.2 p.1 := hcont.comp continuous_swap
  have hDFc : ∀ i : Fin N, Continuous fun p : Config N × ℝ => forceDefect ω f p.2 (Φ p.2 p.1) i := by
    intro i
    have h1 : Continuous fun p : Config N × ℝ =>
        particleForce (maxCutoffKernel ω (shortCutoff N)) (Φ p.2 p.1) i := (hPF i).comp hfl
    have h4 : Continuous fun p : Config N × ℝ => (Φ p.2 p.1 i).1 := (hxc i).comp hfl
    have h3 : Continuous fun p : Config N × ℝ => ((p.2, (Φ p.2 p.1 i).1) : ℝ × Pos) :=
      continuous_snd.prodMk h4
    have h2 := hf.field_continuous.comp h3
    exact (h1.sub h2).congr fun p => rfl
  -- clause 1
  have hF1 : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∫⁻ Z₀, ENNReal.ofReal (∑ i, ‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2) ∂(initialLaw fin N) ≤
        ENNReal.ofReal (max C₁ 0 * (shortCutoff N)⁻¹) := fun t ht =>
    (hC₁ fin hfin f hf h0 N hN Φ hΦ t ht).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  -- one label at one time: `E |ΔF_i|² ≤ C₁ / (N ε)` by exchangeability
  have hlabel : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i : Fin N,
      ∫⁻ Z₀, ENNReal.ofReal (‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2) ∂initialLaw fin N ≤
        ENNReal.ofReal (max C₁ 0 / ((N : ℝ) * shortCutoff N)) := by
    intro t ht i
    have hmeas : ∀ k, Measurable fun Z₀ => ENNReal.ofReal (‖forceDefect ω f t (Φ t Z₀) k‖ ^ 2) :=
      fun k => (((hDFc k).comp (continuous_id.prodMk continuous_const)).norm.pow 2).measurable.ennreal_ofReal
    have hsum : (N : ENNReal) * ∫⁻ Z₀, ENNReal.ofReal (‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2)
        ∂initialLaw fin N ≤ ENNReal.ofReal (max C₁ 0 * (shortCutoff N)⁻¹) := by
      calc (N : ENNReal) * ∫⁻ Z₀, ENNReal.ofReal (‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2)
            ∂initialLaw fin N
          = ∑ _k : Fin N, ∫⁻ Z₀, ENNReal.ofReal (‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2)
              ∂initialLaw fin N := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ k : Fin N, ∫⁻ Z₀, ENNReal.ofReal (‖forceDefect ω f t (Φ t Z₀) k‖ ^ 2)
              ∂initialLaw fin N :=
            Finset.sum_le_sum fun k _ => lintegral_flow_label_le fin hN1 hΦ t
              (fun Z k => ENNReal.ofReal (‖forceDefect ω f t Z k‖ ^ 2))
              (fun σ Z k => by simp only [forceDefect_comp_perm]) i k
        _ = ∫⁻ Z₀, ∑ k, ENNReal.ofReal (‖forceDefect ω f t (Φ t Z₀) k‖ ^ 2) ∂initialLaw fin N :=
            (lintegral_finsetSum _ fun k _ => hmeas k).symm
        _ = ∫⁻ Z₀, ENNReal.ofReal (∑ k, ‖forceDefect ω f t (Φ t Z₀) k‖ ^ 2) ∂initialLaw fin N := by
            refine lintegral_congr fun Z₀ => ?_
            rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
        _ ≤ _ := hF1 t ht
    have hNne : (N : ENNReal) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [show max C₁ 0 / ((N : ℝ) * shortCutoff N) = max C₁ 0 * (shortCutoff N)⁻¹ / N by
        field_simp,
      ENNReal.ofReal_div_of_pos hN0, ENNReal.ofReal_natCast,
      ENNReal.le_div_iff_mul_le (Or.inl hNne) (Or.inl (ENNReal.natCast_ne_top N)), mul_comm]
    exact hsum
  -- Lipschitz field on `[0, T]`
  have hlip : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x y,
      ‖selfField ω f s x - selfField ω f s y‖ ≤ max Cb 0 * ‖x - y‖ := by
    intro s hs x y
    have hb := hVP fin hfin f hf h0 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.field_differentiable s z)
      (fun z _ => (hb.fderiv_field_le z).trans (le_max_left _ _)) convex_univ
      (Set.mem_univ y) (Set.mem_univ x)
  -- clause 2 for one label
  have hclause2 : ∀ i : Fin N, ∫⁻ Z₀, ⨆ t ∈ Set.Icc (0 : ℝ) T,
        ENNReal.ofReal (phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ^ 2) ∂(initialLaw fin N) ≤
      ENNReal.ofReal (C₃ / ((N : ℝ) * shortCutoff N)) := by
    intro i
    have hj : Measurable (fun p : Config N × ℝ =>
        ENNReal.ofReal (‖forceDefect ω f p.2 (Φ p.2 p.1) i‖ ^ 2)) :=
      ((hDFc i).norm.pow 2).measurable.ennreal_ofReal
    have hX0 : 0 ≤ max C₁ 0 / ((N : ℝ) * shortCutoff N) := div_nonneg hC₁0 hNε.le
    calc ∫⁻ Z₀, ⨆ t ∈ Set.Icc (0 : ℝ) T,
          ENNReal.ofReal (phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ^ 2) ∂(initialLaw fin N)
        ≤ ∫⁻ Z₀, ENNReal.ofReal C₂ * (∫⁻ t in Set.Icc (0 : ℝ) T,
            ENNReal.ofReal (‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2)) ∂(initialLaw fin N) :=
          lintegral_mono fun Z₀ => hC₂ ω f φ hφ hlip N Φ hΦ Z₀ i
      _ = ENNReal.ofReal C₂ * ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ Z₀,
            ENNReal.ofReal (‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2) ∂(initialLaw fin N) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_lintegral_swap
              (f := fun Z₀ t => ENNReal.ofReal (‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2))
              hj.aemeasurable]
      _ ≤ ENNReal.ofReal (max C₂ 0) * ∫⁻ _t in Set.Icc (0 : ℝ) T,
            ENNReal.ofReal (max C₁ 0 / ((N : ℝ) * shortCutoff N)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _))
            (setLIntegral_mono measurable_const fun t ht => hlabel t ht i)
      _ = ENNReal.ofReal (C₃ / ((N : ℝ) * shortCutoff N)) := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hX0,
            ← ENNReal.ofReal_mul hC₂0, hC₃]
          congr 1
          field_simp
  refine ⟨fun t ht => (hF1 t ht).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₃0) (by positivity))),
    fun i => (hclause2 i).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC₁0) hNε.le)), ?_⟩
  -- clause 3: the coupling of equal labels
  intro k h
  have hφc : ∀ t, Continuous (φ t 0) := fun t =>
    (hφ.continuous_aux hf).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hS : Measurable (fun (Y : Fin k → Phase) (i : Fin k) (t : ℝ) => φ t 0 (Y i)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (hφc t).measurable.comp (measurable_pi_apply i)
  have hRm : Measurable (fun (Z₀ : Config N) (i : Fin k) => Z₀ (Fin.castLE h i)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hTm : Measurable (fun (Z₀ : Config N) (i : Fin k) (t : ℝ) => Φ t Z₀ (Fin.castLE h i)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (measurable_pi_apply _).comp (measurable_particleFlow hΦ t)
  obtain ⟨Fm, hFdef⟩ : ∃ Fm : Config N → (Fin k → ℝ → Phase) × (Fin k → ℝ → Phase),
      Fm = fun Z₀ => ((fun (i : Fin k) (t : ℝ) => Φ t Z₀ (Fin.castLE h i)),
        (fun (i : Fin k) (t : ℝ) => φ t 0 (Z₀ (Fin.castLE h i)))) := ⟨_, rfl⟩
  have hFm : Measurable Fm := by rw [hFdef]; exact hTm.prodMk (hS.comp hRm)
  have hsupm : ∀ j : Fin N, Measurable fun Z₀ : Config N => ⨆ t ∈ Set.Icc (0 : ℝ) T,
      ENNReal.ofReal (phaseDist (Φ t Z₀ j) (φ t 0 (Z₀ j)) ^ 2) := by
    intro j
    refine LowerSemicontinuous.measurable ?_
    refine lowerSemicontinuous_iSup fun t => lowerSemicontinuous_iSup fun _ => ?_
    refine Continuous.lowerSemicontinuous ?_
    have h1 : Continuous fun Z₀ : Config N => Φ t Z₀ j :=
      (hev j).comp (hcont.comp (continuous_const.prodMk continuous_id))
    have h2 : Continuous fun Z₀ : Config N => φ t 0 (Z₀ j) := (hφc t).comp (hev j)
    unfold phaseDist
    exact ENNReal.continuous_ofReal.comp ((((continuous_fst.comp h1).sub
      (continuous_fst.comp h2)).norm.add ((continuous_snd.comp h1).sub
        (continuous_snd.comp h2)).norm).pow 2)
  refine ⟨(initialLaw fin N).map Fm, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hFm, hFdef]; rfl
  · rw [Measure.map_map measurable_snd hFm]
    have e : (Prod.snd ∘ Fm) =
        (fun (Y : Fin k → Phase) (i : Fin k) (t : ℝ) => φ t 0 (Y i)) ∘
          (fun (Z₀ : Config N) (i : Fin k) => Z₀ (Fin.castLE h i)) := by rw [hFdef]; rfl
    rw [e, ← Measure.map_map hS hRm]
    have hp := isProbabilityMeasure_initialMeasure hfin
    unfold characteristicLaw initialLaw
    rw [pi_map_castLE (initialMeasure fin) h]
  · calc ∫⁻ γ, pathSqDist T γ.1 γ.2 ∂((initialLaw fin N).map Fm)
        ≤ ∫⁻ Z₀, pathSqDist T (Fm Z₀).1 (Fm Z₀).2 ∂initialLaw fin N :=
          lintegral_map_le (fun γ : (Fin k → ℝ → Phase) × (Fin k → ℝ → Phase) =>
            pathSqDist T γ.1 γ.2) hFm.aemeasurable
      _ ≤ ∫⁻ Z₀, ∑ i : Fin k, ⨆ t ∈ Set.Icc (0 : ℝ) T, ENNReal.ofReal
            (phaseDist (Φ t Z₀ (Fin.castLE h i)) (φ t 0 (Z₀ (Fin.castLE h i))) ^ 2)
            ∂initialLaw fin N := by
          refine lintegral_mono fun Z₀ => ?_
          rw [hFdef]
          unfold pathSqDist
          refine iSup₂_le fun t ht => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
          exact Finset.sum_le_sum fun i _ => le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) =>
            ENNReal.ofReal (phaseDist (Φ t Z₀ (Fin.castLE h i))
              (φ t 0 (Z₀ (Fin.castLE h i))) ^ 2)) t ht
      _ = ∑ i : Fin k, ∫⁻ Z₀, ⨆ t ∈ Set.Icc (0 : ℝ) T, ENNReal.ofReal
            (phaseDist (Φ t Z₀ (Fin.castLE h i)) (φ t 0 (Z₀ (Fin.castLE h i))) ^ 2)
            ∂initialLaw fin N :=
          lintegral_finsetSum _ fun i _ => hsupm (Fin.castLE h i)
      _ ≤ ∑ _i : Fin k, ENNReal.ofReal (C₃ / ((N : ℝ) * shortCutoff N)) :=
          Finset.sum_le_sum fun i _ => hclause2 _
      _ = ENNReal.ofReal (k * (C₃ / ((N : ℝ) * shortCutoff N))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((max C₁ 0 + C₃) * k / ((N : ℝ) * shortCutoff N)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e : (max C₁ 0 + C₃) * k / ((N : ℝ) * shortCutoff N) =
              k * (C₃ / ((N : ℝ) * shortCutoff N)) + max C₁ 0 * k / ((N : ℝ) * shortCutoff N) := by
            ring
          rw [e]
          exact le_add_of_nonneg_right
            (div_nonneg (mul_nonneg hC₁0 (Nat.cast_nonneg _)) hNε.le)


end CoulombCutoff
