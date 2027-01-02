module

public import VPFPChaos.Tracking.H2.Close.FinF1
public import VPFPChaos.Tracking.H2.Close.FinH
public import VPFPChaos.Tracking.H2.Close.FinM
public import VPFPChaos.Tracking.H2.Close.FinM2
public import VPFPChaos.Tracking.H2.Close.FinB2
public import VPFPChaos.Tracking.H2.Close.AsmTransfer

/-!
# H2 closing, FinF2: the three integrand families and their per-time identities

`H1` is the `genK` drift term, `H2` the flux term, `H3` the signed source term and `H3a` its
absolute value. Each family gives a clamped functional (`trkH2f_Gen`) which is bounded,
jointly measurable, and identifies with the corresponding time-`q` pairing.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

noncomputable def trkH2f_H1 (φ : Pos → ℝ) (N : ℕ) (ν : ℝ) (E : ℝ → Pos → Pos) {n k : ℕ}
    (hk : k ≤ n) (ψ : (Fin k → Phase) → ℝ) : ℝ → (Fin n → Phase) → ℝ :=
  fun τ z => genK ν ψ (trkH2_sub hk z) (trkH2_drift φ (trkH2_a N) N E k τ (trkH2_sub hk z))

noncomputable def trkH2f_H2 (φ : Pos → ℝ) (N : ℕ) (E : ℝ → Pos → Pos) {n k : ℕ}
    (hk : k ≤ n) (ψ : (Fin k → Phase) → ℝ) : ℝ → (Fin n → Phase) → ℝ :=
  fun τ z => trkH2_fluxAt φ (trkH2_a N) N E hk τ ψ z

noncomputable def trkH2f_H3 (φ : Pos → ℝ) (N : ℕ) (ν : ℝ) (E : ℝ → Pos → Pos) {n k : ℕ}
    (hk : k ≤ n) (α : ℝ) (Gfun : ℝ → Phase → Pos) (ψ : (Fin k → Phase) → ℝ) :
    ℝ → (Fin n → Phase) → ℝ :=
  fun τ z => trkH2_psiPre hk ψ z * trkH2_sourceAt φ N ν E k hk α Gfun τ z

noncomputable def trkH2f_H3a (φ : Pos → ℝ) (N : ℕ) (ν : ℝ) (E : ℝ → Pos → Pos) {n k : ℕ}
    (hk : k ≤ n) (α : ℝ) (Gfun : ℝ → Phase → Pos) (ψ : (Fin k → Phase) → ℝ) :
    ℝ → (Fin n → Phase) → ℝ :=
  fun τ z => |trkH2f_H3 φ N ν E hk α Gfun ψ τ z|

lemma trkH2f_H3_meas {φ : Pos → ℝ} {N n k : ℕ} {ν t T α : ℝ} {E : ℝ → Pos → Pos}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hk : k ≤ n)
    (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2)) (ht : 0 < t) (htT : t ≤ T)
    (hB : trkH2_Backward ν t E u Gfun)
    {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Measurable (fun x : ℝ × (Fin n → Phase) =>
      trkH2f_H3 φ N ν E hk α Gfun ψ (trkH2f_cl t x.1) x.2) := by
  have hps : Measurable (fun z : Fin n → Phase => trkH2_psiPre hk ψ z) :=
    hψ.continuous.measurable.comp (measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply (Fin.castLE hk i)))
  exact ((hps.comp measurable_snd).mul (trkH2f_source_meas hk hφ hN hE ht htT hB))

/-- The clamped `genK` family is the hk-marginal term. -/
lemma trkH2f_H1_eq {φ : Pos → ℝ} {m b M0 T : ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos}
    {ν t α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hT : 0 ≤ T)
    (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hsol : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    {mfun : ℝ → ℝ} (hk : k ≤ n) (htT : t ≤ T) (ht : 0 < t)
    (hB : trkH2_Backward ν t E u Gfun) {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {q : ℝ} (hq0 : 0 ≤ q) (hqt : q ≤ t) :
    ∫ z, genK ν ψ z (trkH2_drift φ (trkH2_a N) N E k q z)
        ∂(trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t q)
      = ∫ p, trkH2f_Gen φ m N b M0 T E n hN0 hn ν hν Gfun α t k u mfun
          (trkH2f_H1 φ N ν E hk ψ) q p ∂(sampleLaw n fIn W) := by
  have hcl : trkH2f_cl t q = q := trkH2f_cl_eq ⟨hq0, hqt⟩
  have hsub : ∀ w : Fin k → Phase, trkH2_sub (le_refl k) w = w := fun w => funext fun i => rfl
  have h := (trkH2f_H1_meas (t := t) (ν := ν) (E := E) (φ := φ) (N := N) (k := k)
    (le_refl k) hφ hN hE hψ).comp
    (measurable_const.prodMk measurable_id :
      Measurable fun w : Fin k → Phase => ((trkH2f_cl t q), w))
  have e : (fun w : Fin k → Phase => genK ν ψ w (trkH2_drift φ (trkH2_a N) N E k q w))
      = (fun w : Fin k → Phase => (fun x : ℝ × (Fin k → Phase) =>
          genK ν ψ (trkH2_sub (le_refl k) x.2)
            (trkH2_drift φ (trkH2_a N) N E k (trkH2f_cl t x.1) (trkH2_sub (le_refl k) x.2)))
          ((trkH2f_cl t q), w)) := by
    funext w
    simp only [hcl, hsub]
  have hm : Measurable (fun w : Fin k → Phase =>
      genK ν ψ w (trkH2_drift φ (trkH2_a N) N E k q w)) := by
    rw [e]; exact h
  have hkint := trkH2f_hk_meas (m := m) (b := b) (M0 := M0) (mfun := mfun) (α := α)
    hφ hN hE hN0 hn hν hT fIn W hW Z hsol htT hB ht hk hq0 hqt
    (fun w : Fin k → Phase => genK ν ψ w (trkH2_drift φ (trkH2_a N) N E k q w)) hm
  rw [hkint]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  rw [trkH2f_Gen_of_mem mfun hN0 hn hν _ ⟨hq0, hqt⟩ p]
  rfl

/-- The flux pairing at time `q` is the clamped functional of the flux family. -/
lemma trkH2f_fluxPair_eq {φ : Pos → ℝ} {m b M0 T : ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos}
    {ν t α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hT : 0 ≤ T)
    (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hsol : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    {mfun : ℝ → ℝ} {t : ℝ} (htT : t ≤ T) (hk : k ≤ n)
    {ψ : (Fin k → Phase) → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hqt : q ≤ t) :
    trkH2_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z t q ψ
      = ∫ p, trkH2f_Gen φ m N b M0 T E n hN0 hn ν hν Gfun α t k u mfun
          (trkH2f_H2 φ N E hk ψ) q p ∂(sampleLaw n fIn W) := by
  have key := trkH2a_transfer (m := m) (b := b) (M0 := M0) (T := T) (α := α) (u := u)
    (Gfun := Gfun) (mfun := mfun) (q := q) (t := t) hφ hN hE hN0 hn hν hT fIn W hW Z hsol htT hk
    hq0 hqt (trkH2_fluxAt φ (trkH2_a N) N E hk q ψ)
  unfold trkH2_fluxPair
  refine (integral_congr_ae (ae_of_all _ fun ω => rfl)).trans (key.trans ?_)
  exact integral_congr_ae (ae_of_all _ fun p =>
    (trkH2f_Gen_of_mem mfun hN0 hn hν (trkH2f_H2 φ N E hk ψ) ⟨hq0, hqt⟩ p).symm)

/-- Pointwise identification of the absolute source integrand. -/
lemma trkH2f_abs_pt {φ : Pos → ℝ} {N n k : ℕ} {ν : ℝ} {E : ℝ → Pos → Pos} (hk : k ≤ n)
    (α : ℝ) (Gfun : ℝ → Phase → Pos) (ψ : (Fin k → Phase) → ℝ) (q : ℝ) (c : ℝ)
    (z : Fin n → Phase) :
    c * |trkH2_sourceAt φ N ν E k hk α Gfun q z| * |ψ (trkH2_sub hk z)|
      = c * trkH2f_H3a φ N ν E hk α Gfun ψ q z := by
  simp only [trkH2f_H3a, trkH2f_H3, trkH2_psiPre, abs_mul]
  ring

/-- The absolute-source pairing at time `q` is the clamped functional of the absolute family. -/
lemma trkH2f_absSource_eq {φ : Pos → ℝ} {m b M0 T : ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos}
    {ν t α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hT : 0 ≤ T)
    (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hsol : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    {mfun : ℝ → ℝ} {t : ℝ} (htT : t ≤ T) (hk : k ≤ n)
    {ψ : (Fin k → Phase) → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hqt : q ≤ t) :
    trkH2_absSourcePair φ m N ν b M0 T E k hk α u Gfun mfun fIn W Z t q ψ
      = ∫ p, trkH2f_Gen φ m N b M0 T E n hN0 hn ν hν Gfun α t k u mfun
          (trkH2f_H3a φ N ν E hk α Gfun ψ) q p ∂(sampleLaw n fIn W) := by
  have key := trkH2a_transfer (m := m) (b := b) (M0 := M0) (T := T) (α := α) (u := u)
    (Gfun := Gfun) (mfun := mfun) (q := q) (t := t) hφ hN hE hN0 hn hν hT fIn W hW Z hsol htT hk
    hq0 hqt (trkH2f_H3a φ N ν E hk α Gfun ψ q)
  unfold trkH2_absSourcePair
  refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans (key.trans ?_)
  · exact trkH2f_abs_pt hk α Gfun ψ q _ (Z ω q)
  exact integral_congr_ae (ae_of_all _ fun p =>
    (trkH2f_Gen_of_mem mfun hN0 hn hν (trkH2f_H3a φ N ν E hk α Gfun ψ) ⟨hq0, hqt⟩ p).symm)

/-- The three families are uniformly bounded on the live region. -/
lemma trkH2f_families_bound {φ : Pos → ℝ} {m b M0 T : ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos}
    {ν t α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hk : k ≤ n)
    (hφ : trkH2_Mollifier φ) (hN : 2 ≤ N) (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    (ht : 0 < t) (htT : t ≤ T) (hB : trkH2_Backward ν t E u Gfun)
    {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    {K : ℝ} (hK : IsC3b ψ K) {C₀ : ℝ} (hEb : ∀ s ∈ Icc (0 : ℝ) t, ∀ x, ‖E s x‖ ≤ C₀) :
    ∃ C : ℝ, ∀ r ∈ Icc (0 : ℝ) t, ∀ p : Config n × Noise n,
      ENNReal.ofReal r < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p →
      |trkH2f_H1 φ N ν E hk ψ r (trkH2a_R N n hN0 hn ν hν p r.toNNReal)| ≤ C ∧
      |trkH2f_H2 φ N E hk ψ r (trkH2a_R N n hN0 hn ν hν p r.toNNReal)| ≤ C ∧
      |trkH2f_H3 φ N ν E hk α Gfun ψ r (trkH2a_R N n hN0 hn ν hν p r.toNNReal)| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := trkH2f_pieces_bound (m := m) (b := b) (M0 := M0) (T := T) (α := α)
    hk hφ hN hN0 hn hν ht htT hB hψ hψc hK hEb
  refine ⟨C, fun r hr p hl => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := hC r hr p hl
  exact ⟨h1, h2, h3⟩

end VPFPChaos.Tracking.H2.Close
