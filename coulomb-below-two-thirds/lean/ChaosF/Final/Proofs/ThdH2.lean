module

public import ChaosF.Final.Proofs.ThdH1

/-! # Part G, step H2: the reference flow exists for thermal and base data (`thd_fl_referenceFlow`)

Copies of `RepulsiveChaos.reference_local_flow`, `reference_local_unique`, `reference_window_pair`,
`referenceFlow_exists_proof` (`Infra/Flow/Reference.lean`) with `FlowData` in place of `RepulsiveData`, and
`reference_field_lip` replaced by `thd_fl_field_lip` (H1).  The only other inputs are the generic ODE lemmas of
`CoulombCutoff` (`exists_flow_of_lipschitz_timedep`, `vlasovFlow_measurePreserving`, `ODE_solution_unique_of_mem_Ioo`),
which do not mention the data.

Conversions: `FlowData.of_base` (`BaseData`, same constant `C`) and `FlowData.of_thermal` (`ThermalData`, same `C`). -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology CoulombCutoff
open scoped NNReal ENNReal ContDiff

variable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}

/-- A base datum (`BaseData`) gives the flow class, with the same constant `C` of the field. -/
theorem FlowData.of_base (h : BaseData T pad C c f) : FlowData T pad C c f where
  toDensData := h.toDensData
  equation := h.equation
  field_lip t ht x := h.field_derivatives t ht (x, 0) 1 (by norm_num)
  field_bound t ht x := by
    have h0 := h.field_derivatives t ht (x, 0) 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at h0

/-- A thermal datum (`ThermalData`) gives the flow class, with the same constant `C` of the field. -/
theorem FlowData.of_thermal {γ : ℝ} (h : ThermalData γ T pad C c f) : FlowData T pad C c f where
  toDensData := h.toDensData
  equation := h.equation
  field_lip t ht x := h.field_derivatives t ht (x, 0) 1 (by norm_num)
  field_bound t ht x := by
    have h0 := h.field_derivatives t ht (x, 0) 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at h0

/-- A local frozen flow on a closed subinterval (`reference_local_flow`). -/
theorem thd_fl_local_flow (hf : FlowData T pad C c f) {a b : ℝ}
    (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (hab : a < b) :
    ∃ ψ : ℝ → ℝ → Phase → Phase,
      (∀ t z, ψ t t z = z) ∧
      (∀ t z s, s ∈ Ioo a b →
        HasDerivAt (fun u => ψ u t z) ((ψ s t z).2, E f s (ψ s t z).1) s) ∧
      (∀ r s t z, ψ r s (ψ s t z) = ψ r t z) ∧
      Continuous (fun p : ℝ × ℝ × Phase => ψ p.1 p.2.1 p.2.2) ∧
      (∀ s t, MeasurePreserving (ψ s t) volume volume) := by
  let k : ℝ → ℝ := fun t => max a (min b t)
  have hk : Continuous k := continuous_const.max (continuous_const.min continuous_id)
  have hki : ∀ t, k t ∈ paddedWindow T pad := fun t =>
    ⟨ha.1.trans_le (le_max_left _ _), (max_le hab.le (min_le_left _ _)).trans_lt hb.2⟩
  have hke : ∀ t ∈ Ioo a b, k t = t := fun t ht => by
    dsimp [k]; rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
  let G : ℝ → Pos → Pos := fun t => E f (k t)
  have hGc : Continuous (fun p : ℝ × Pos => G p.1 p.2) := thd_fl_clamped_field hf k hk hki
  have hGL : ∀ t, LipschitzWith (⟨C, hf.C_pos.le⟩ : NNReal) (G t) :=
    fun t => thd_fl_field_lip hf (k t) (hki t)
  have hFc : Continuous (Function.uncurry (vlasovField G)) := by
    unfold Function.uncurry vlasovField
    exact continuous_snd.snd.prodMk (hGc.comp (continuous_fst.prodMk continuous_snd.fst))
  have hFL := lipschitzWith_vlasovField hGL
  obtain ⟨ψ, hψ⟩ := exists_flow_of_lipschitz_timedep hFc hFL
  refine ⟨ψ, hψ.self, ?_, fun r s t z => (timedepFlow_comp hFc hFL hψ r s t z).symm,
    hψ.continuous_joint hFL, fun s t => vlasovFlow_measurePreserving hGc hGL hψ s t⟩
  intro t z s hs
  simpa [vlasovField, G, hke s hs] using hψ.deriv t z s

/-- Two frozen flows agree where their intervals overlap (`reference_local_unique`). -/
theorem thd_fl_local_unique (hf : FlowData T pad C c f)
    {a b a' b' : ℝ} {ψ ψ' : ℝ → ℝ → Phase → Phase}
    (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad)
    (hself : ∀ t z, ψ t t z = z) (hself' : ∀ t z, ψ' t t z = z)
    (hd : ∀ t z s, s ∈ Ioo a b →
        HasDerivAt (fun u => ψ u t z) ((ψ s t z).2, E f s (ψ s t z).1) s)
    (hd' : ∀ t z s, s ∈ Ioo a' b' →
        HasDerivAt (fun u => ψ' u t z) ((ψ' s t z).2, E f s (ψ' s t z).1) s)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hs' : s ∈ Ioo a' b') (ht' : t ∈ Ioo a' b') (z : Phase) :
    ψ s t z = ψ' s t z := by
  let K : NNReal := max 1 ⟨C, hf.C_pos.le⟩
  have hL (u : ℝ) (hu : u ∈ Ioo (max a a') (min b b')) :
      LipschitzWith K (vlasovField (E f) u) := by
    have hpad : u ∈ paddedWindow T pad :=
      ⟨ha.1.trans_le ((le_max_left a a').trans hu.1.le),
        ((hu.2.le.trans (min_le_left b b'))).trans_lt hb.2⟩
    have h := lipschitzWith_vlasovField (G := fun _ => E f u)
      (fun _ => thd_fl_field_lip hf u hpad) u
    exact h
  have htI : t ∈ Ioo (max a a') (min b b') := ⟨max_lt ht.1 ht'.1, lt_min ht.2 ht'.2⟩
  have hsI : s ∈ Ioo (max a a') (min b b') := ⟨max_lt hs.1 hs'.1, lt_min hs.2 hs'.2⟩
  exact ODE_solution_unique_of_mem_Ioo (K := K) (v := vlasovField (E f)) (s := fun _ => univ)
    (fun u hu => (hL u hu).lipschitzOnWith) htI
    (fun u hu => ⟨hd t z u ⟨(le_max_left _ _).trans_lt hu.1, hu.2.trans_le (min_le_left _ _)⟩, mem_univ _⟩)
    (fun u hu => ⟨hd' t z u ⟨(le_max_right _ _).trans_lt hu.1, hu.2.trans_le (min_le_right _ _)⟩, mem_univ _⟩)
    (by rw [hself, hself']) hsI

/-- Any two times of the padded window lie in a common open subinterval (`reference_window_pair`). -/
theorem thd_fl_window_pair {s t : ℝ} (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad) :
    ∃ a b : ℝ, a ∈ paddedWindow T pad ∧ b ∈ paddedWindow T pad ∧ a < b ∧
      s ∈ Ioo a b ∧ t ∈ Ioo a b := by
  let a := (-pad + min s t) / 2
  let b := (T + pad + max s t) / 2
  have hmin : -pad < min s t := lt_min hs.1 ht.1
  have hmax : max s t < T + pad := max_lt hs.2 ht.2
  have hal : -pad < a := by dsimp [a]; linarith
  have har : a < min s t := by dsimp [a]; linarith
  have hbl : max s t < b := by dsimp [b]; linarith
  have hbr : b < T + pad := by dsimp [b]; linarith
  have hs' : s ∈ Ioo a b := ⟨har.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hbl⟩
  have ht' : t ∈ Ioo a b := ⟨har.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hbl⟩
  exact ⟨a, b, ⟨hal, hs'.1.trans hs.2⟩, ⟨hs.1.trans hs'.2, hbr⟩, hs'.1.trans hs'.2, hs', ht'⟩

/-- **(2) The reference flow exists for thermal and base data**, with the conclusions of `referenceFlow_exists`:
the flow preserves volume and transports `f_t` to `f_s` (`referenceFlow_exists_proof`, with `FlowData`). -/
theorem thd_fl_referenceFlow (hf : FlowData T pad C c f) :
    ∃ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ ∧
      ∀ s ∈ paddedWindow T pad, ∀ t ∈ paddedWindow T pad,
      MeasurePreserving (φ s t) volume volume ∧
      (CoulombCutoff.initialMeasure (f t)).map (φ s t) =
        CoulombCutoff.initialMeasure (f s) := by
  classical
  let W := {p : ℝ × ℝ // p.1 ∈ paddedWindow T pad ∧ p.2 ∈ paddedWindow T pad ∧ p.1 < p.2}
  let I (w : W) := Ioo w.val.1 w.val.2
  have hI (w : W) : I w ⊆ paddedWindow T pad := fun _ h =>
    ⟨w.property.1.1.trans h.1, h.2.trans w.property.2.1.2⟩
  have hw (w : W) := thd_fl_local_flow hf w.property.1 w.property.2.1 w.property.2.2
  choose ψ hψ using hw
  have hpair {s t : ℝ} (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad) :
      ∃ w : W, s ∈ I w ∧ t ∈ I w := by
    obtain ⟨a, b, ha, hb, hab, hs', ht'⟩ := thd_fl_window_pair (T := T) (pad := pad) hs ht
    exact ⟨⟨(a, b), ha, hb, hab⟩, hs', ht'⟩
  let φ : ℝ → ℝ → Phase → Phase := fun s t z =>
    if h : ∃ w : W, s ∈ I w ∧ t ∈ I w then ψ h.choose s t z else z
  have hglue (w : W) {s t : ℝ} (hs : s ∈ I w) (ht : t ∈ I w) (z : Phase) :
      φ s t z = ψ w s t z := by
    have hex : ∃ w : W, s ∈ I w ∧ t ∈ I w := ⟨w, hs, ht⟩
    change (if h : ∃ w : W, s ∈ I w ∧ t ∈ I w then ψ h.choose s t z else z) = _
    rw [dite_eq_left hex]
    exact thd_fl_local_unique hf hex.choose.property.1 hex.choose.property.2.1
      (hψ hex.choose).1 (hψ w).1 (hψ hex.choose).2.1 (hψ w).2.1
      hex.choose_spec.1 hex.choose_spec.2 hs ht z
  have hself : ∀ t ∈ paddedWindow T pad, ∀ z, φ t t z = z := by
    intro t ht z
    obtain ⟨w, hw, _⟩ := hpair ht ht
    rw [hglue w hw hw, (hψ w).1]
  have hd : ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad, ∀ z,
      HasDerivAt (fun u => φ u t z) ((φ s t z).2, E f s (φ s t z).1) s := by
    intro t ht s hs z
    obtain ⟨w, hs', ht'⟩ := hpair hs ht
    have he : (fun u => ψ w u t z) =ᶠ[𝓝 s] (fun u => φ u t z) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs'] with u hu
      exact (hglue w hu ht' z).symm
    rw [hglue w hs' ht']
    exact ((hψ w).2.1 t z s hs').congr_of_eventuallyEq he.symm
  have hcomp : ∀ r ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
      ∀ t ∈ paddedWindow T pad, ∀ z, φ r s (φ s t z) = φ r t z := by
    intro r hr s hs t ht z
    have hmin : min r (min s t) ∈ paddedWindow T pad := by
      exact ⟨lt_min hr.1 (lt_min hs.1 ht.1), (min_le_left _ _).trans_lt hr.2⟩
    have hmax : max r (max s t) ∈ paddedWindow T pad := by
      exact ⟨hr.1.trans_le (le_max_left _ _), max_lt hr.2 (max_lt hs.2 ht.2)⟩
    obtain ⟨w, hwmin, hwmax⟩ := hpair hmin hmax
    have hr' : r ∈ I w := ⟨hwmin.1.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hwmax.2⟩
    have hs' : s ∈ I w := ⟨hwmin.1.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hwmax.2⟩
    have ht' : t ∈ I w := ⟨hwmin.1.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hwmax.2⟩
    rw [hglue w hr' hs', hglue w hs' ht', hglue w hr' ht', (hψ w).2.2.1]
  have hjoint : ContinuousOn (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2)
      (paddedWindow T pad ×ˢ (paddedWindow T pad ×ˢ (univ : Set Phase))) := by
    intro p hp
    obtain ⟨w, hs, ht⟩ := hpair hp.1 hp.2.1
    have he : (fun q : ℝ × ℝ × Phase => ψ w q.1 q.2.1 q.2.2) =ᶠ[𝓝 p]
        (fun q => φ q.1 q.2.1 q.2.2) := by
      have hs' : ∀ᶠ q : ℝ × ℝ × Phase in 𝓝 p, q.1 ∈ I w :=
        continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hs)
      have ht' : ∀ᶠ q : ℝ × ℝ × Phase in 𝓝 p, q.2.1 ∈ I w :=
        continuous_snd.fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)
      filter_upwards [hs', ht'] with q hq hq'
      exact (hglue w hq hq' q.2.2).symm
    exact ((hψ w).2.2.2.1.continuousAt.congr he).continuousWithinAt
  refine ⟨φ, ⟨hself, hd, hcomp, hjoint⟩, ?_⟩
  intro s hs t ht
  obtain ⟨w, hs', ht'⟩ := hpair hs ht
  have hmp : MeasurePreserving (φ s t) volume volume := by
    rw [show φ s t = ψ w s t from funext (hglue w hs' ht')]
    exact (hψ w).2.2.2.2 s t
  refine ⟨hmp, ?_⟩
  have hconst (a b : ℝ) (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (z : Phase) :
      f a (φ a b z) = f b z := by
    have hD : ∀ r ∈ paddedWindow T pad, HasDerivAt (fun r => f r (φ r b z)) 0 r := by
      intro r hr
      have hcurve := (hasDerivAt_id r).prodMk (hd b hb r hr z)
      have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
      have hF : HasFDerivAt (fun p : ℝ × Phase => f p.1 p.2)
          (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (r, φ r b z)) (r, φ r b z) :=
        ((hf.smooth4.contDiffAt (hopen.mem_nhds ⟨hr, mem_univ _⟩)).differentiableAt (by norm_num)).hasFDerivAt
      exact (hF.comp_hasDerivAt r hcurve).congr_deriv (hf.equation r hr _)
    have h := (show IsOpen (paddedWindow T pad) from isOpen_Ioo).is_const_of_deriv_eq_zero
      (convex_Ioo _ _).isPreconnected
      (fun r hr => (hD r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hD r hr).deriv) ha hb
    rwa [hself b hb] at h
  have hcont : ∀ a b, a ∈ I w → b ∈ I w → Continuous (φ a b) := by
    intro a b ha hb
    rw [show φ a b = ψ w a b from funext (hglue w ha hb)]
    exact (hψ w).2.2.2.1.comp (by fun_prop : Continuous (fun z : Phase => (a, b, z)))
  have hinv (a b : ℝ) (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (z : Phase) :
      φ b a (φ a b z) = z := by rw [hcomp b hb a ha b hb, hself b hb]
  let e : Phase ≃ₜ Phase :=
    { toFun := φ s t, invFun := φ t s, left_inv := hinv s t hs ht, right_inv := hinv t s ht hs,
      continuous_toFun := hcont s t hs' ht', continuous_invFun := hcont t s ht' hs' }
  unfold CoulombCutoff.initialMeasure
  rw [map_withDensity_of_measurePreserving hmp e.measurableEmbedding (hinv s t hs ht)]
  congr 1
  funext z
  simp only [Function.comp_apply]
  rw [hconst t s ht hs]

/-- The reference flow of base data (`BaseData`). -/
theorem thd_fl_referenceFlow_base (h : BaseData T pad C c f) : ∃ φ, ReferenceFlow T pad f φ :=
  let ⟨φ, hφ, _⟩ := thd_fl_referenceFlow (FlowData.of_base h); ⟨φ, hφ⟩

/-- The reference flow of thermal data (`ThermalData`, same constant `C`). -/
theorem thd_fl_referenceFlow_thermal {γ : ℝ} (h : ThermalData γ T pad C c f) :
    ∃ φ, ReferenceFlow T pad f φ :=
  let ⟨φ, hφ, _⟩ := thd_fl_referenceFlow (FlowData.of_thermal h); ⟨φ, hφ⟩

end ChaosF.Thd
