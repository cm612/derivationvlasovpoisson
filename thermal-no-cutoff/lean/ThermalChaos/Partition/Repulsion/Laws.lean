module
public import ThermalChaos.Partition.Defs
public import ThermalChaos.Setting.Equilibrium
public import ThermalChaos.Infra.Green
public import ThermalChaos.Infra.OneSided
public import ThermalChaos.Infra.Flow
public import CoulombCutoff.Infra.Probability.Superadditivity
public import CoulombCutoff.Infra.Probability.Pinsker
public import CoulombCutoff.Infra.Probability.Entropy

/-! Proof file for the laws part of `Partition/Repulsion.lean` and `Partition/Marked.lean`:
product laws with prescribed marks, positions marginal, Gibbs variational inequality,
symmetry of the laws, and block marginals (Pinsker and superadditivity). -/

@[expose] public section
namespace ThermalChaos.PartitionProofs
open ThermalChaos MeasureTheory InformationTheory Set
open scoped ENNReal
set_option linter.style.haveILetI false

theorem pm_prob (g : Geometry) (Cρ : ℝ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (N k : ℕ) (x : Fin N → Position g) : IsProbabilityMeasure (markedLaw g ρ k x) := by
  haveI := mu_probability g Cρ ρ hρ
  unfold markedLaw
  haveI : ∀ i : Fin N, IsProbabilityMeasure
      (if (i : ℕ) < k then Measure.dirac (x i) else mu g ρ) := fun i => by
    split_ifs <;> infer_instance
  infer_instance

theorem pm_zero (g : Geometry) (ρ : Position g → ℝ) {N : ℕ} (x : Fin N → Position g) :
    markedLaw g ρ 0 x = Measure.pi (fun _ : Fin N => mu g ρ) := by
  unfold markedLaw
  simp

theorem pm_phase_fst (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) (β : ℝ)
    (hβ : 0 < β) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) :
    (phaseLaw g β ρ).map Prod.fst = mu g ρ := by
  obtain ⟨hmeas, -, -, -⟩ := hρ
  have hmax : 0 ≤ maxwell β := fun v => by
    unfold maxwell
    have : 0 < β / (2 * Real.pi) := by positivity
    positivity
  have hmaxm : Measurable (maxwell β) := by
    unfold maxwell; fun_prop
  have hfac : phaseLaw g β ρ = ((positionMeasure g).withDensity (fun x => ENNReal.ofReal (ρ x))).prod
      (volume.withDensity (fun v => ENNReal.ofReal (maxwell β v))) := by
    rw [prod_withDensity (μ := positionMeasure g) (ν := (volume : Measure Pos))
      (f := fun x => ENNReal.ofReal (ρ x)) (g := fun v => ENNReal.ofReal (maxwell β v))
      (ENNReal.measurable_ofReal.comp hmeas) (ENNReal.measurable_ofReal.comp hmaxm)]
    unfold phaseLaw phaseMeasure thermalDensity
    congr 1
    funext z
    rw [ENNReal.ofReal_mul' (hmax z.2)]
  have hint : ∫ v, maxwell β v = 1 := (EquilibriumProofs.ea_maxwell β hβ).2
  have hone : (volume.withDensity (fun v => ENNReal.ofReal (maxwell β v))) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (EquilibriumProofs.ea_maxwell β hβ).1
        (Filter.Eventually.of_forall hmax), hint, ENNReal.ofReal_one]
  rw [hfac, Measure.map_fst_prod, hone, one_smul]
  rfl

theorem pm_positions (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) (β : ℝ)
    (hβ : 0 < β) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    (initialLaw g β ρ N).map (fun Z i => (Z i).1) = Measure.pi (fun _ : Fin N => mu g ρ) := by
  haveI := mu_probability g Cρ ρ hρ
  have h := pm_phase_fst g hg Cρ hCρ β hβ ρ hρ
  have hs : SigmaFinite (Measure.map (fun z : Phase g => z.1) (phaseLaw g β ρ)) := by
    rw [show (fun z : Phase g => z.1) = Prod.fst from rfl, h]; infer_instance
  unfold initialLaw
  have := Measure.pi_map_pi (μ := fun _ : Fin N => phaseLaw g β ρ)
    (f := fun _ => fun z : Phase g => z.1) (fun _ => measurable_fst.aemeasurable)
  rw [show (fun z : Phase g => z.1) = Prod.fst from rfl] at this
  simpa [h] using this

theorem markedLaw_facts_proof (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (β : ℝ) (hβ : 0 < β) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (N : ℕ) (k : ℕ) (x : Fin N → Position g) :
    IsProbabilityMeasure (markedLaw g ρ k x) ∧
    markedLaw g ρ 0 x = Measure.pi (fun _ : Fin N => mu g ρ) ∧
    (initialLaw g β ρ N).map (fun Z i => (Z i).1) = Measure.pi (fun _ : Fin N => mu g ρ) :=
  ⟨pm_prob g Cρ ρ hρ N k x, pm_zero g ρ x, pm_positions g hg Cρ hCρ β hβ ρ hρ N⟩

/-- Generic Gibbs variational inequality (proved in the plan, 15 lines). -/
theorem gibbs_variational_proof {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ⊤)
    (f : α → ℝ) (_hf : Measurable f) (hfP : Integrable f P)
    (hfQ : Integrable (fun x => Real.exp (f x)) Q) :
    ∫ x, f x ∂P ≤ (klDiv P Q).toReal + Real.log (∫ x, Real.exp (f x) ∂Q) := by
  have hPQ : P ≪ Q := (klDiv_ne_top_iff.1 hkl).1
  have hint : Integrable (llr P Q) P := (klDiv_ne_top_iff.1 hkl).2
  have : IsProbabilityMeasure (Q.tilted f) := isProbabilityMeasure_tilted hfQ
  have hQt : P ≪ Q.tilted f := hPQ.trans (absolutelyContinuous_tilted hfQ)
  have hint2 : Integrable (llr P (Q.tilted f)) P := integrable_llr_tilted_right hPQ hfP hint hfQ
  have h1 := integral_llr_add_sub_measure_univ_nonneg hQt hint2
  have h2 := integral_llr_tilted_right hPQ hfP hfQ hint
  have h3 : (klDiv P Q).toReal = ∫ x, llr P Q x ∂P := toReal_klDiv_of_measure_eq hPQ (by simp)
  simp at h1
  linarith

theorem laws_symmetric_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ π : Equiv.Perm (Fin N), (F g s β ρ N t).map (fun Z i => Z (π i)) = F g s β ρ N t) ∧
    ∀ G : Set (Config g N), MeasurableSet G → SymmetricEvent g G →
      ∀ π : Equiv.Perm (Fin N), (conditionalF g s β ρ G t).map (fun Z i => Z (π i)) =
        conditionalF g s β ρ G t := by
  obtain ⟨hlt, hflow, hkill, hsym⟩ := flow_measurable g hg s N hN
  have hph : IsProbabilityMeasure (phaseLaw g β ρ) :=
    FlowProofs.fe_phase_probability g hg s β Cρ hβ hCρ ρ heq
  have hperm : ∀ π : Equiv.Perm (Fin N), (initialLaw g β ρ N).map (fun Z i => Z (π i)) =
      initialLaw g β ρ N := fun π => CoulombCutoff.pi_map_perm (phaseLaw g β ρ) π
  have hmeasπ : ∀ π : Equiv.Perm (Fin N), Measurable (fun (Z : Config g N) i => Z (π i)) :=
    fun π => measurable_pi_iff.2 (fun i => measurable_pi_apply _)
  have hmeasπK : ∀ π : Equiv.Perm (Fin N), Measurable (fun (Z : KilledConfig g N) i => Z (π i)) :=
    fun π => measurable_pi_iff.2 (fun i => measurable_pi_apply _)
  have hkm : Measurable (killedFlow g s t (N := N)) :=
    (hkill).comp (measurable_const.prodMk measurable_id)
  have hequiv : ∀ π : Equiv.Perm (Fin N), (fun (Y : KilledConfig g N) i => Y (π i)) ∘ killedFlow g s t =
      killedFlow g s t ∘ (fun (Z : Config g N) i => Z (π i)) := by
    intro π; funext Z
    exact ((hsym t ht).2.2 π Z).symm
  constructor
  · intro π
    unfold F
    rw [Measure.map_map (hmeasπK π) hkm, hequiv π, ← Measure.map_map hkm (hmeasπ π), hperm π]
  · intro G hG hGs π
    unfold conditionalF conditioned
    rw [Measure.map_map (hmeasπK π) hkm, hequiv π, ← Measure.map_map hkm (hmeasπ π)]
    congr 1
    have hGπ : (fun (Z : Config g N) i => Z (π i)) ⁻¹' G = G := by
      ext Z; exact (hGs π Z).symm
    rw [Measure.map_smul]
    congr 1
    have := Measure.restrict_map (μ := initialLaw g β ρ N) (hmeasπ π) hG
    rw [hGπ, hperm π] at this
    exact this.symm
    exact (hmeasπ π).aemeasurable

theorem block_marginal_tv_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (P : Measure (KilledConfig g N)) [IsProbabilityMeasure P]
    (hsym : ∀ π : Equiv.Perm (Fin N), P.map (fun Z i => Z (π i)) = P)
    (C₁ : ℝ) (hC₁ : 0 ≤ C₁) (hkl : klDiv P (Q g β ρ N) ≤ ENNReal.ofReal C₁)
    (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ N) :
    tvDist (marginal g hk P) (Q g β ρ k) / 2 ≤ Real.sqrt (C₁ * k / N) := by
  have hph : IsProbabilityMeasure (phaseLaw g β ρ) :=
    FlowProofs.fe_phase_probability g hg s β Cρ hβ hCρ ρ heq
  set ν : Measure (KilledPhase g) := (phaseLaw g β ρ).map Sum.inl with hν
  have hνp : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  set n := N / k with hn
  have hn1 : 1 ≤ n := (Nat.one_le_div_iff (by omega)).2 hk
  have hnk : n * k ≤ N := Nat.div_mul_le_self N k
  have hmain := CoulombCutoff.klDiv_marginal_mul_le ν hnk P hsym hk
  have hPk : IsProbabilityMeasure (marginal g hk P) :=
    by unfold marginal; infer_instance
  have hQk : IsProbabilityMeasure (Q g β ρ k) := by unfold Q; infer_instance
  have hKN : klDiv P (Measure.pi fun _ : Fin N => ν) ≤ ENNReal.ofReal C₁ := hkl
  have h2 : (n : ℝ≥0∞) * klDiv (marginal g hk P) (Q g β ρ k) ≤ ENNReal.ofReal C₁ :=
    hmain.trans hKN
  have hfin : klDiv (marginal g hk P) (Q g β ρ k) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (by exact_mod_cast (by omega : n ≠ 0))] at h2
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h2)
  set K : ℝ := (klDiv (marginal g hk P) (Q g β ρ k)).toReal with hK
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hnK : (n : ℝ) * K ≤ C₁ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₁, ENNReal.toReal_natCast] at this
  have hpin := CoulombCutoff.tvDist_le_sqrt_klDiv (marginal g hk P) (Q g β ρ k) hfin
  have htv0 : 0 ≤ tvDist (marginal g hk P) (Q g β ρ k) := by
    exact tvDist_nonneg
  have htv2 : (tvDist (marginal g hk P) (Q g β ρ k))^2 ≤ 2 * K := by
    calc _ ≤ (Real.sqrt (2 * K))^2 := by gcongr
      _ = 2 * K := Real.sq_sqrt (by positivity)
  have hNle : (N : ℝ) ≤ 2 * k * n := by
    have h1 : N < k * (n + 1) := Nat.lt_mul_div_succ N (by omega)
    have h3 : k * (n + 1) = k * n + k := by ring
    have h4 : k ≤ k * n := Nat.le_mul_of_pos_right k hn1
    have h5 : N ≤ 2 * (k * n) := by omega
    have : (N : ℝ) ≤ 2 * ((k * n : ℕ) : ℝ) := by exact_mod_cast h5
    push_cast at this
    linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
  have hKle : K ≤ C₁ / n := by rw [le_div_iff₀ hn0]; linarith
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  have : K / 2 ≤ C₁ * k / N := by
    calc K / 2 ≤ C₁ / n / 2 := by linarith
      _ = C₁ / (2 * n) := by field_simp
      _ ≤ C₁ * k / N := by
        rw [div_le_div_iff₀ (by positivity) hN0]
        nlinarith [mul_nonneg hC₁ (sub_nonneg.2 hNle)]
  nlinarith

end ThermalChaos.PartitionProofs
