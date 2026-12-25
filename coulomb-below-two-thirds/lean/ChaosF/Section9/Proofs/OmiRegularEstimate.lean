module

public import ChaosF.Section9.Proofs.OmiRegularTotal
public import ChaosF.Section9.Proofs.OmiRegularScalar
public import ChaosF.Section9.Proofs.OmiRegularGain
public import ChaosF.Section9.Proofs.OmiRegularStep
public import ChaosF.Section9.Proofs.OmiRegularOld

/-! # The regular-pair estimate on a single step -/

@[expose] public section
namespace ChaosF.Proofs
open S3 S9 Set MeasureTheory Classical

theorem omi_regular_log_le {L A B : ℝ} {a b : ℕ} (hL : 1 ≤ L) (hb : 0 ≤ B)
    (hAB : A ≤ B) (hab : a ≤ b) : A*L^a ≤ B*L^b :=
  (mul_le_mul_of_nonneg_right hAB (pow_nonneg (zero_le_one.trans hL) _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hab) hb)

theorem omi_regular_sqrt {N : ℕ} (hN : 2 ≤ N) (E : Env) (hβ : BetaRange E.β) :
    Real.sqrt (charge N / E.ε N) ≤ 1 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' := zero_lt_one.trans_le hn
  rw [Real.sqrt_le_iff,one_pow]
  refine ⟨zero_le_one,?_⟩
  change (N:ℝ)⁻¹ / (N:ℝ)^(-E.β) ≤ 1
  rw [← Real.rpow_neg_one,← Real.rpow_sub hn']
  exact Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith [hβ.2])

theorem omi_regular_estimate (T pad Cf cf : ℝ) (hT : 0<T) (r : RunConst) (hr : r.Pos) (m : ℕ) :
    ∃ K : ℝ, 0<K ∧ ∃ k N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ Z : ℝ → Config N, E.Solution Z → ∀ te : ℝ,
      ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
      let l := j / (nOuter T N * nInner T N)
      let I := R.inner E Z te j
      ∀ M Λ : ℝ, K * logScale N ^ k ≤ M → Λ ≤ M →
      ∀ (m₁ : ℕ) (S Ex : Finset (Fin N)), I.IsList Z Λ m₁ S →
      (∀ i, i ∉ I.J → i ∉ Ex → (I.regComp Z i).card ≤ m) →
      (Ex.card:ℝ)*r.m₀ ≤ M * I.P →
      (∀ i, (∫ u in I.a..I.b, ∑ j ∈ Finset.univ.filter
        (fun j => j ≠ i ∧ dm N ≤ ‖(Z u i).1-(Z u j).1‖),
        charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖) ≤ M * scH N) →
      (∫ u in I.a..I.b, ∑ i ∈ Sᶜ \ I.J, ∑ j ∈ (Sᶜ \ I.J).filter
        (fun j => i < j ∧ ‖(Z u i).1-(Z u j).1‖ < dm N), Fω E (Z u) i j) ≤
      4*M^3 * (I.P * omi_regular_price N E.β + omi_regular_work E Z te R l I.a I.b) := by
  obtain ⟨C,hC,Nc,hc⟩ := omi_regular_step m
  obtain ⟨D,W,hD,hW,Nd,hd⟩ := omi_regular_old T pad Cf cf r hr
  obtain ⟨Ng,hg⟩ := omi_regular_grid T hT
  have hR₀ := hr.2.2.1
  let K := 1+C+D+W+r.C
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,r.m+4,Nc+Nd+Ng,?_⟩
  intro E hE hET N hn hN Z hZ te R hR j hj l I M Λ hM hΛ m₁ S Ex hS hEx hx hfar
  obtain ⟨hl,hJ,ha,hab,hb,hlen⟩ := hg N (by omega) hN E hET R Z te j hj
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hH : 0 < scH N := powScale_pos _ (by omega)
  have hH₁ : scH N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num [eta])
  have hL := st_logScale_one hN
  have hL₀ := zero_le_one.trans hL
  have hMk (A : ℝ) (a : ℕ) (hA : A ≤ K) (ha : a ≤ r.m+4) : A*logScale N^a ≤ M :=
    (omi_regular_log_le hL hk.le hA ha).trans hM
  have hM₁ : 1 ≤ M := by
    simpa using hMk 1 0 (by unfold K; linarith) (Nat.zero_le _)
  have hM₀ := zero_le_one.trans hM₁
  have hMC : C * logScale N ≤ M := by simpa using hMk C 1 (by unfold K; linarith) (by omega)
  have hMD : D * logScale N ≤ M := by simpa using hMk D 1 (by unfold K; linarith) (by omega)
  have hMW := hMk W 4 (by unfold K; linarith) (by omega)
  have hMR := hMk r.C r.m (by unfold K; linarith) (by omega)
  let B := omi_regular_mixed E Z I.J I.a I.b
  let X := Ex \ I.J
  have hX : X ⊆ I.Jᶜ := fun _ hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
  have hX' : (X.card:ℝ)*r.m₀ ≤ M * I.P :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
      (Nat.cast_nonneg r.m₀)).trans hx
  have hA : 0 ≤ M*scH N := mul_nonneg hM₀ hH.le
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab fun u _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg hq (norm_nonneg _)
  have hP : 0 ≤ I.P := by
    change 0 ≤ likelihoodScale N + ((I.touched Z).card:ℝ)
    unfold likelihoodScale
    positivity
  have hsc : I.b ≤ I.a+1 := by change I.b-I.a ≤ scH N at hlen; linarith
  have hbase := hc E hE.cut hE.beta N (by omega) hN Z hZ I hab hsc (min_le_left _ _)
    Λ m₁ S Ex hS hEx _ B hA hfar le_rfl
  have hold := hd E hE hET N (by omega) hN Z hZ te R hR j hj X hX _ B hA hfar le_rfl
  let D₀ := R.block E Z te l
  let H := R.H l
  let δ := H.displacedImpulse D₀ (I.b-D₀.t₀) - H.displacedImpulse D₀ (I.a-D₀.t₀)
  have hl' : l < nSteps (blockLen E.T N) te := by rw [hET]; exact hl
  obtain ⟨hready,hh,_⟩ := hR l hl'
  have hδ : 0 ≤ δ := omi_regular_disp_nonneg hN D₀ hready.physical H hh
    (sub_nonneg.mpr ha) (by gcongr)
    (by change I.b ≤ D₀.t₀+D₀.tf at hb; linarith only [hb])
  have hfinal : omi_regular_work E Z te R l I.a I.b = B + δ := by
    unfold B
    change I.J = R.U E Z te l at hJ
    rw [hJ]
    rfl
  rw [hfinal]
  refine (hbase.trans (add_le_add le_rfl hold)).trans ?_
  have he : 0 ≤ E.ε N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hu : 0 ≤ 1/sc eUm N + scH N/sc ehs N := by unfold sc; positivity
  have hv : 0 ≤ 1+scH N/sc ehs N := by unfold sc; positivity
  exact omi_regular_scalar hP (div_nonneg hq he) (Real.sqrt_nonneg _)
    (omi_regular_sqrt hN E hE.beta) hH.le hu hv hB hδ hM₁
    ((Nat.cast_nonneg _).trans hS.missing) (mul_le_mul_of_nonneg_right hΛ hP)
    (by positivity) hX' hA le_rfl (by positivity) hMC (by positivity) hMD
    (by positivity) hMR (by positivity) hMW

end ChaosF.Proofs
