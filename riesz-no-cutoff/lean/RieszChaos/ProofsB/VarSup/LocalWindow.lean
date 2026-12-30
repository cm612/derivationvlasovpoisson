module

public import RieszChaos.ProofsB.VarSup.LocalOperator
public import RieszChaos.ProofsB.VarSup.EncounterWindow

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

set_option maxHeartbeats 200000 in
private theorem varSup_local_window_phaseDist (x y : Phase) :
    phaseDist x y ≤ 2 * ‖x - y‖ := by
  let z := x - y
  change Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ 2 * ‖z‖
  have hx : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hy : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  rw [← Real.sqrt_sq (show 0 ≤ 2 * ‖z‖ by positivity)]
  apply Real.sqrt_le_sqrt
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx 2, pow_le_pow_left₀ (norm_nonneg _) hy 2]

set_option maxHeartbeats 200000 in
private theorem varSup_local_window_lip {α κ L H E S t : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (h : VarSupLocal α κ L H E S f)
    (hframe : IsVlasovFrame α κ f Φ) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hI : Icc 0 t ⊆ profileTimeInterval κ) (hsmall : (1 + 2 * L) * t ≤ 1 / 2) :
    ∀ s ∈ Icc 0 t, ∀ x y : Phase, dist (Φ s 0 x) (Φ s 0 y) ≤ 2 * dist x y := by
  intro s hs x y
  let I := Icc 0 t
  let D := fun r => Φ r 0 x - Φ r 0 y
  let A := fun r => vlasovField α f r (Φ r 0 x) - vlasovField α f r (Φ r 0 y)
  let K := 1 + 2 * L
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, ht⟩
  have hDer (r : ℝ) (hr : r ∈ I) : HasDerivWithinAt D (A r) I r :=
    ((hframe.characteristics.deriv r (hI hr) 0 (hI h0) x).sub
      (hframe.characteristics.deriv r (hI hr) 0 (hI h0) y)).mono hI
  have hAn (r : ℝ) (hr : r ∈ I) : ‖A r‖ ≤ K * ‖D r‖ := by
    change ‖((D r).2, rieszField α f r (Φ r 0 x).1 - rieszField α f r (Φ r 0 y).1)‖ ≤ _
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have hv : ‖(D r).2‖ ≤ ‖D r‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      exact hv.trans (le_mul_of_one_le_left (norm_nonneg _) hK)
    · calc
        _ ≤ L * phaseDist (Φ r 0 x) (Φ r 0 y) := h.lip r (hI hr) _ _
        _ ≤ L * (2 * ‖D r‖) :=
          mul_le_mul_of_nonneg_left (varSup_local_window_phaseDist _ _) hL
        _ ≤ K * ‖D r‖ := by dsimp [K]; nlinarith [norm_nonneg (D r)]
  have hcont : ContinuousOn (fun r => ‖D r‖) I :=
    fun r hr => (hDer r hr).continuousWithinAt.norm
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ hcont
  let M := ‖D u‖
  have hmove : ‖D u - D 0‖ ≤ (K * M) * ‖u - 0‖ :=
    (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hDer
      (fun r hr => (hAn r hr).trans (mul_le_mul_of_nonneg_left (hmax hr) hK0)) h0 hu
  have huNorm : ‖u - 0‖ ≤ t := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact hu.2
  have hhalf : ‖D u - D 0‖ ≤ M / 2 := calc
    _ ≤ (K * M) * ‖u - 0‖ := hmove
    _ ≤ (K * M) * t := mul_le_mul_of_nonneg_left huNorm (mul_nonneg hK0 (norm_nonneg _))
    _ = (K * t) * M := by ring
    _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
    _ = M / 2 := by ring
  have hD0 : D 0 = x - y := by simp only [D, hframe.characteristics.identity 0 (hI h0)]
  have htri : M ≤ ‖D u - D 0‖ + ‖x - y‖ := by
    simpa only [sub_add_cancel, hD0] using norm_add_le (D u - D 0) (D 0)
  rw [dist_eq_norm, dist_eq_norm]
  exact (hmax hs).trans (by linarith)

set_option maxHeartbeats 200000 in
/-- The local profile bounds give a common short window for the encounter. -/
theorem varSup_local_window {α κ : ℝ} (hκ : 0 < κ + 1) (d : VarSupDirections)
    (L H E S c F : ℝ) (hL : 0 ≤ L) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hc : 0 < c) (hF : 0 < F) :
    ∃ δ ∈ Ioc 0 (κ + 1), ∀ {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase},
      VarSupLocal α κ L H E S f → IsVlasovFrame α κ f Φ →
      (∀ s ∈ profileTimeInterval κ, Measurable (f s)) →
      (∀ s ∈ profileTimeInterval κ, ∀ z : Phase, ‖z‖ ≤ 4 → c ≤ f s z) →
      (∀ z, f 0 z ≤ F) →
      (∀ s ∈ profileTimeInterval κ, ∀ z : Phase,
        ‖d.L⁻¹ • velocityScore f s z - Real.cos (d.L * z.2 0) • d.e‖ ≤ d.θ / 4) →
      ∀ t ∈ Ioc 0 δ, VarSupWindow d α t E S 2 c F f Φ := by
  have hfreq : 0 < d.L := zero_lt_one.trans_le d.hL
  let a := 1 / (2 * (1 + 2 * L))
  let b := d.δ / (E + 1)
  let g := (d.L / 8192) / (1 + 2 * S * E)
  let δ := min (min (κ + 1) 1) (min a (min b g))
  have hδ : 0 < δ := lt_min (lt_min hκ zero_lt_one)
    (lt_min (by dsimp [a]; positivity)
      (lt_min (by dsimp [b]; positivity [d.hδ]) (by dsimp [g]; positivity)))
  have hδκ : δ ≤ κ + 1 := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨δ, ⟨hδ, hδκ⟩, ?_⟩
  intro f Φ h hframe hmeas hlow hhigh hosc t ht
  have ht1 : t ≤ 1 := ht.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hta : t ≤ a := ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htb : t ≤ b := ht.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have htg : t ≤ g := ht.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hlipTime : (1 + 2 * L) * t ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * (1 + 2 * L) by positivity)).mp hta
    linarith only [hh]
  have hEt : E * t ≤ d.δ := by
    have hh := (le_div_iff₀ (show 0 < E + 1 by positivity)).mp htb
    linarith only [hh, ht.1]
  have hcost : t * (2 * S * E) ≤ d.L / 8192 := by
    have hh := (le_div_iff₀ (show 0 < 1 + 2 * S * E by positivity)).mp htg
    linarith only [hh, ht.1]
  have hI : Icc 0 t ⊆ profileTimeInterval κ :=
    fun _ hs => ⟨hs.1, hs.2.trans (ht.2.trans hδκ)⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval κ := ⟨le_rfl, hκ.le⟩
  have hder (z) (s) (hs : s ∈ Icc 0 t) : HasDerivWithinAt (fun u => Φ u 0 z)
      (vlasovField α f s (Φ s 0 z)) (Icc 0 t) s :=
    (hframe.characteristics.deriv s (hI hs) 0 h0 z).mono hI
  have hflow (z) : ContinuousOn (fun s => Φ s 0 z) (Icc 0 t) :=
    fun s hs => (hder z s hs).continuousWithinAt
  exact {
    ht := ⟨ht.1, ht1⟩
    hE := hE
    hS := hS
    hB := by norm_num
    hc := hc
    hF := hF
    hEt := hEt
    hcost := hcost
    prob := fun _ hs => hframe.isProbabilityMeasure_vlasovMeasure h.prob (hI hs)
    meas := fun s hs => hmeas s (hI hs)
    low := fun s hs => hlow s (hI hs)
    high := hhigh
    id := hframe.characteristics.identity 0 h0
    push := fun s hs => hframe.pushes_measure s (hI hs)
    deriv := hder
    lip := varSup_local_window_lip h hframe hL ht.1.le hI hlipTime
    field := fun s hs x => h.field s (hI hs) (x, 0)
    score := fun s hs => h.score s (hI hs)
    osc := fun s hs => hosc s (hI hs)
    fieldc := fun z => h.fieldc.comp
      (continuousOn_id.prodMk (continuous_fst.comp_continuousOn (hflow z)))
      (fun _ hs => ⟨hI hs, mem_univ _⟩)
    scorec := fun z => h.scorec.comp (continuousOn_id.prodMk (hflow z))
      (fun _ hs => ⟨hI hs, mem_univ _⟩) }

end RieszChaos.ProofsB
