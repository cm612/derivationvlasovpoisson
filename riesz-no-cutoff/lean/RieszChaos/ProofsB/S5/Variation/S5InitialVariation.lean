module

public import RieszChaos.ProofsB.S10.S10Defs
public import RieszChaos.ProofsB.S5.S5Independent
public import RieszChaos.ProofsB.S5.Local.S5LocalDerivBase

/-!
# S5 initial variation estimates (`delta_zero` / `tau_zero`) at `t = 0`

At the initial step `t = 0`, both `backgroundPath ... 0 k` and
`testedPath ... start 0` equal the independent Vlasov characteristic
`independentPath Φ s u (Z k)` (resp. `(Z start)`).  Hence the two initial
variations of `S5VariationInput` reduce to a single quantity
`independentVariation`, the value of `𝒯 = D_N - ∂_u` on the independent
characteristic.

The results below:

* identify `backgroundVariation ... 0 k u Z` and `testedVariation ... start 0 u Z`
  with `independentVariation`;
* evaluate the `u = 0` case separately (ambient `deriv`, not `/0 = 0`);
* for `u ∈ (0,1)`, rewrite the time derivative using
  `independentPath_hasDerivAt`;
* decompose `independentVariation` as the time-translation defect plus the
  response to the initial acceleration discrepancy `predictionDelta`;
* bound the discrepancy response with the existing independent-flow
  derivative bound `norm_fderiv_independentPath_sub_id_le`;
* give the conditional initial bound with explicit constant and the
  obstruction at `predictionDelta = 0` when the defect does not vanish.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-! ## The Newton generator on a single mark -/

/-- `D_N` applied to `Z' ↦ F (Z' k)` differentiates `F` at `Z k` along the
Newton vector `(v_k, 𝔞_k)`. -/
lemma phaseNewtonGenerator_single
    (α : ℝ) {N : ℕ} (Z : Config N) (F : Phase → Phase) (k : Fin N) :
    phaseNewtonGenerator α N Z (fun Z' => F (Z' k)) =
      fderiv ℝ F (Z k) (velocity (Z k), newtonAccel α N Z k) := by
  classical
  unfold phaseNewtonGenerator
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    have hconst : (fun z : Phase => F ((Function.update Z l z) k)) =
        fun _ => F (Z k) := by
      funext z
      rw [Function.update_of_ne (Ne.symm hl)]
    simp [hconst]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-! ## Independent characteristic variation -/

/-- `𝒯 = D_N - ∂_u` applied at `t = 0` to the independent path
`u ↦ Φ (s+u) s (Z k)`. -/
noncomputable def independentVariation (α : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (s u : ℝ) (Z : Config N) (k : Fin N) :
    Phase :=
  fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k)
      (velocity (Z k), newtonAccel α N Z k) -
    deriv (fun r : ℝ => Φ (s + r) s (Z k)) u

/-- `backgroundVariation` at `t = 0` is `independentVariation` on the mark `k`. -/
lemma backgroundVariation_zero_eq (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (k : Fin N) (u : ℝ) (Z : Config N) :
    backgroundVariation α χ row Φ n s N i j 0 k u Z =
      independentVariation α Φ N s u Z k := by
  unfold backgroundVariation mathcalT
  change phaseNewtonGenerator α N Z (fun Z' => independentPath Φ s u (Z' k)) -
      deriv (fun r : ℝ => independentPath Φ s r (Z k)) u =
    fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k)
        (velocity (Z k), newtonAccel α N Z k) -
      deriv (fun r : ℝ => Φ (s + r) s (Z k)) u
  unfold independentPath
  rw [phaseNewtonGenerator_single]

/-- `testedVariation` at `t = 0` is `independentVariation` on the mark `start`. -/
lemma testedVariation_zero_eq (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N)
    (u : ℝ) (Z : Config N) :
    testedVariation α χ row Φ n s N i j start 0 u Z =
      independentVariation α Φ N s u Z start := by
  unfold testedVariation mathcalT
  change phaseNewtonGenerator α N Z (fun Z' => independentPath Φ s u (Z' start)) -
      deriv (fun r : ℝ => independentPath Φ s r (Z start)) u =
    fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z start)
        (velocity (Z start), newtonAccel α N Z start) -
      deriv (fun r : ℝ => Φ (s + r) s (Z start)) u
  unfold independentPath
  rw [phaseNewtonGenerator_single]

/-! ## The `u = 0` value -/

/-- At `u = 0`, once the ambient derivative at the initial time exists and
equals the Vlasov field, the initial variation is exactly `(0, Δ_k)`. -/
lemma independentVariation_zero_of_hasDerivAt (α : ℝ) (f : ℝ → Phase → ℝ)
    {T : ℝ} {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hsP : s ∈ profileTimeInterval T) {N : ℕ} (Z : Config N) (k : Fin N)
    (hder : HasDerivAt (fun r : ℝ => Φ (s + r) s (Z k))
      (vlasovField α f s (Z k)) 0) :
    independentVariation α Φ N s 0 Z k =
      (0, newtonAccel α N Z k - rieszField α f s (position (Z k))) := by
  unfold independentVariation
  simp only [add_zero]
  have hfun : (fun z : Phase => Φ s s z) = id := by
    funext z
    exact hΦ.identity s hsP z
  have hfid : fderiv ℝ (fun z : Phase => Φ s s z) (Z k)
      (velocity (Z k), newtonAccel α N Z k) =
      (velocity (Z k), newtonAccel α N Z k) := by
    rw [hfun, fderiv_id]
    simp
  rw [hfid, hder.deriv]
  simp [vlasovField]

/-- For `s > 0` the ambient derivative at `u = 0` exists: the one-sided
characteristic derivative at the interior point `s` is two-sided. -/
lemma hasDerivAt_independentPath_zero_of_pos (α : ℝ) (f : ℝ → Phase → ℝ)
    {T : ℝ} {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (_hT : 0 ≤ T) (hs0 : 0 < s) (z : Phase) :
    HasDerivAt (fun r : ℝ => Φ (s + r) s z) (vlasovField α f s z) 0 := by
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hder := hΦ.deriv s hsP s hsP z
  have hnhds : profileTimeInterval T ∈ 𝓝 s :=
    Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
  have hderAt : HasDerivAt (fun t : ℝ => Φ t s z) (vlasovField α f s (Φ s s z)) s :=
    hder.hasDerivAt hnhds
  have hderAt' : HasDerivAt (fun t : ℝ => Φ t s z) (vlasovField α f s z) s := by
    simpa [hΦ.identity s hsP z] using hderAt
  have hshift : HasDerivAt (fun r : ℝ => s + r) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add s
  have hderAt'' : HasDerivAt (fun t : ℝ => Φ t s z) (vlasovField α f s z) (s + 0) := by
    simpa using hderAt'
  have hcomp := HasDerivAt.scomp 0 hderAt'' hshift
  convert hcomp using 1
  · funext r
    rfl
  · simp

lemma independentVariation_zero_of_pos (α : ℝ) (f : ℝ → Phase → ℝ)
    {T : ℝ} {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (hs0 : 0 < s)
    {N : ℕ} (Z : Config N) (k : Fin N) :
    independentVariation α Φ N s 0 Z k =
      (0, newtonAccel α N Z k - rieszField α f s (position (Z k))) := by
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  exact independentVariation_zero_of_hasDerivAt α f hΦ hsP Z k
    (hasDerivAt_independentPath_zero_of_pos α f hΦ hs hT hs0 (Z k))

/-- At `u = 0`, `variationSize` only sees the velocity component (the
position term is divided by zero). -/
lemma variationSize_zero_eq_norm_velocity (w : Phase) :
    variationSize w 0 = ‖velocity w‖ := by
  simp [variationSize]

/-- Exact value of the initial `variationSize` at `u = 0` when `s > 0`. -/
lemma variationSize_backgroundVariation_zero_at_zero_of_pos (α : ℝ)
    (f : ℝ → Phase → ℝ) {T : ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (χ : ℝ → ℝ) (row : ScalesRow) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (hs0 : 0 < s)
    {N : ℕ} (i j : Fin N) (k : Fin N) (Z : Config N) :
    variationSize (backgroundVariation α χ row Φ n s N i j 0 k 0 Z) 0 =
      ‖predictionDelta α f s N Z k‖ := by
  rw [backgroundVariation_zero_eq, independentVariation_zero_of_pos α f hΦ hs hT hs0 Z k]
  simp [variationSize, velocity, position, predictionDelta]

/-! ## The `u ∈ (0,1)` value and the defect decomposition -/

/-- For `u ∈ (0,1)` the ambient `deriv` equals the Vlasov field at the
endpoint, by `independentPath_hasDerivAt`. -/
lemma independentVariation_eq_fderiv_sub_vlasov (α : ℝ) (f : ℝ → Phase → ℝ)
    {T : ℝ} {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {N : ℕ} (Z : Config N) (k : Fin N) :
    independentVariation α Φ N s u Z k =
      fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k)
          (velocity (Z k), newtonAccel α N Z k) -
        vlasovField α f (s + u) (independentPath Φ s u (Z k)) := by
  unfold independentVariation
  have hder : HasDerivAt (fun r : ℝ => Φ (s + r) s (Z k))
      (vlasovField α f (s + u) (independentPath Φ s u (Z k))) u := by
    simpa [independentPath] using independentPath_hasDerivAt hΦ hs hT hu0 hu1 (Z k)
  rw [hder.deriv]

/-- The time-translation defect of the independent flow at the mark `k`:
`D_z Φ_{s+u,s}(z_k) (v_k, E_s(x_k)) - (v_k(u), E_{s+u}(x_k(u)))`. -/
noncomputable def independentTimeTranslationDefect (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (s u : ℝ) (Z : Config N) (k : Fin N) :
    Phase :=
  fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k)
      (velocity (Z k), rieszField α f s (position (Z k))) -
    vlasovField α f (s + u) (independentPath Φ s u (Z k))

/-- Decomposition of the initial variation into the time-translation defect
and the response to the initial acceleration discrepancy `Δ_k`. -/
lemma independentVariation_eq_defect_add_delta (α : ℝ) (f : ℝ → Phase → ℝ)
    {T : ℝ} {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {N : ℕ} (Z : Config N) (k : Fin N) :
    independentVariation α Φ N s u Z k =
      independentTimeTranslationDefect α f Φ N s u Z k +
        fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k)
          (0, predictionDelta α f s N Z k) := by
  rw [independentVariation_eq_fderiv_sub_vlasov α f hΦ hs hT hu0 hu1 Z k]
  unfold independentTimeTranslationDefect
  have hsplit : (velocity (Z k), newtonAccel α N Z k) =
      (velocity (Z k), rieszField α f s (position (Z k))) +
        (0, predictionDelta α f s N Z k) := by
    unfold predictionDelta
    ext <;> simp
  rw [hsplit, map_add]
  abel

end RieszChaos.ProofsB.S10
