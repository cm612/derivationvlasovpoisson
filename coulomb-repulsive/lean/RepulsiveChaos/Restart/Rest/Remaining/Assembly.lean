module
public import RepulsiveChaos.Restart.Rest.Remaining.AssemblyTime

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Algebra of the far term: `W ≤ c₁c₀D`, `Q ≤ C₃ L^k ℓ` give the product bound of `step_split_bound`. -/
theorem term1_alg (L ℓ D R W Q Cd Cc Crow C3 c1c0 Cfar : ℝ) (kk kr : ℕ) (hL : 1 ≤ L) (hℓ : 0 ≤ ℓ)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hCd : 0 ≤ Cd) (hCc : 0 ≤ Cc) (hCrow : 0 ≤ Crow) (hC3 : 0 ≤ C3)
    (hc : 0 ≤ c1c0) (hkr : kr ≤ kk) (hW0 : 0 ≤ W) (hW : W ≤ c1c0 * D) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ C3 * L^kk * ℓ) (hCfar : c1c0*(4*Cd*Crow+8*Cc) ≤ Cfar) :
    W * (Q * (4*Cd*(Crow*L^kr*(R+ℓ*D)) + 8*Cc*R)) ≤
      D*(C3*L^kk*ℓ)*(Cfar*L^kk*(R+ℓ*D)) := by
  have hL0 : 0 ≤ L := by linarith
  have hLk : 1 ≤ L^kk := one_le_pow₀ hL
  have hLk0 : 0 ≤ L^kk := by linarith
  have hLkr : L^kr ≤ L^kk := pow_le_pow_right₀ hL hkr
  have hLkr0 : 0 ≤ L^kr := pow_nonneg hL0 kr
  have hM : 0 ≤ R + ℓ*D := add_nonneg hR (mul_nonneg hℓ hD)
  have hRM : R ≤ L^kk*(R+ℓ*D) := by nlinarith [mul_nonneg (sub_nonneg.2 hLk) hM]
  have hA : 4*Cd*(Crow*L^kr*(R+ℓ*D)) + 8*Cc*R ≤ (4*Cd*Crow+8*Cc)*L^kk*(R+ℓ*D) := by
    have h1 : Crow*L^kr*(R+ℓ*D) ≤ Crow*L^kk*(R+ℓ*D) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLkr hCrow) hM
    have h2 : 4*Cd*(Crow*L^kr*(R+ℓ*D)) ≤ 4*Cd*(Crow*L^kk*(R+ℓ*D)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 8*Cc*R ≤ 8*Cc*(L^kk*(R+ℓ*D)) := mul_le_mul_of_nonneg_left hRM (by linarith)
    have h5 : 4*Cd*(Crow*L^kk*(R+ℓ*D)) + 8*Cc*(L^kk*(R+ℓ*D)) = (4*Cd*Crow+8*Cc)*L^kk*(R+ℓ*D) := by ring
    linarith [h2, h3, h5]
  have hinner0 : 0 ≤ 4*Cd*(Crow*L^kr*(R+ℓ*D)) + 8*Cc*R :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith) hCd) (mul_nonneg (mul_nonneg hCrow hLkr0) hM))
      (mul_nonneg (by linarith) hR)
  have hB : Q * (4*Cd*(Crow*L^kr*(R+ℓ*D)) + 8*Cc*R) ≤ (C3*L^kk*ℓ) * ((4*Cd*Crow+8*Cc)*L^kk*(R+ℓ*D)) :=
    mul_le_mul hQ hA hinner0 (mul_nonneg (mul_nonneg hC3 hLk0) hℓ)
  have hfin : (c1c0*D) * ((C3*L^kk*ℓ) * ((4*Cd*Crow+8*Cc)*L^kk*(R+ℓ*D))) =
      D*(C3*L^kk*ℓ)*((c1c0*(4*Cd*Crow+8*Cc))*L^kk*(R+ℓ*D)) := by ring
  have hbig : D*(C3*L^kk*ℓ)*((c1c0*(4*Cd*Crow+8*Cc))*L^kk*(R+ℓ*D)) ≤ D*(C3*L^kk*ℓ)*(Cfar*L^kk*(R+ℓ*D)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCfar hLk0) hM)
      (mul_nonneg hD (mul_nonneg (mul_nonneg hC3 hLk0) hℓ))
  calc W * (Q * (4*Cd*(Crow*L^kr*(R+ℓ*D)) + 8*Cc*R))
      ≤ (c1c0*D) * ((C3*L^kk*ℓ) * ((4*Cd*Crow+8*Cc)*L^kk*(R+ℓ*D))) :=
        mul_le_mul hW hB (mul_nonneg hQ0 hinner0) (mul_nonneg hc hD)
    _ = D*(C3*L^kk*ℓ)*((c1c0*(4*Cd*Crow+8*Cc))*L^kk*(R+ℓ*D)) := hfin
    _ ≤ D*(C3*L^kk*ℓ)*(Cfar*L^kk*(R+ℓ*D)) := hbig

/-- Algebra of the near term. -/
theorem term3_alg (ℓ Qn Cn Lkn Lk C3 Z : ℝ) (hℓ : 0 ≤ ℓ) (hQ0 : 0 ≤ Qn)
    (hQ : Qn ≤ C3 * Lk * ℓ) (hCn : 0 ≤ Cn) (hLkn : Lkn ≤ Lk) (hLkn0 : 0 ≤ Lkn) (hZ : 0 ≤ Z) :
    Qn * Cn * Lkn * Z ≤ (C3 * Lk * ℓ) * (Cn * Lk * Z) := by
  have h1 : Cn * Lkn * Z ≤ Cn * Lk * Z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLkn hCn) hZ
  calc Qn * Cn * Lkn * Z = Qn * (Cn * Lkn * Z) := by ring
    _ ≤ (C3 * Lk * ℓ) * (Cn * Lk * Z) :=
        mul_le_mul hQ h1 (mul_nonneg (mul_nonneg hCn hLkn0) hZ) (hQ0.trans hQ)

theorem logScale_ge_one {N : ℕ} (hN : 2 ≤ N) : 1 ≤ logScale N := by
  unfold logScale
  have h2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  refine (Real.le_log_iff_exp_le (by positivity)).2 ?_
  linarith [Real.exp_one_lt_d9]

/-- Remaining-pairs assembly: `step_remaining_pairs` with the near integral (`near_slice_integral`, IP3-6)
taken as the hypothesis `hnear`, in its exact plan form. -/
theorem remaining_pairs_assembly (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (tuning : StepTuning) (ht : tuning.Valid) (B : ℝ) (hB : 0 < B) (meshPower : ℕ) (C₃ : ℝ) (K₃ : ℕ)
    (hnear : ∀ Cc : ℝ, ∃ Cn : ℝ, 0 < Cn ∧ ∃ Kn N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ →
      s.tuning = tuning → s.f = f → ∀ S : Finset (Fin N), GeometricStepOutput s S C₃ K₃ →
      s.b ≤ T → s.a ≤ s.b → s.b - s.a ≤ stepLength tuning N →
      (∀ t ∈ Icc s.a s.b, (∀ z : Phase, |∫ a, pairScore f (nearForce χ δ σ N) t z a ∂markLaw f t| ≤ Cc*radiusR δ N)) →
        charge N * ∫ u in Icc s.a s.b, ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (if ¬ excludedPair tuning s S i j ∧ ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N then
            |centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j)| else 0) ≤
        ((N-S.card:ℕ):ℝ)*Cn*logScale N^Kn*((scatterS δ N)^2+scatterS δ N*spacingD N+spacingD N*radiusR δ N)) :
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
      (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧ ab.2-ab.1 ≤ stepLength tuning N) →
    ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
      ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
        let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
        ∀ S : Finset (Fin N), GeometricStepOutput s S C₃ K₃ →
          |charge N * ∫ u in Icc s.a s.b, (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              (if (i ∈ S ∧ j ∈ S) ∨ (i ∈ largeLabels tuning (physical s) s.a s.b ∧
                  j ∈ componentLabels (physical s) s.a s.b (stepSide tuning N) i) then 0 else
                centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j)))| ≤
            spacingD N*likelihoodScale δ N*(N:ℝ)^(-γ) := by
  obtain ⟨Cc, hCc0, Nc, hcentAll⟩ := centring_means_bound δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  obtain ⟨Cn, hCn0, Kn, Nn, hnear'⟩ := hnear Cc
  have hc0 : 0 < tuning.c₀ := ht.1
  have hc1 : 0 < tuning.c₁ := ht.2.2.1
  obtain ⟨Crow, hCrow0, Krow, Nrow, hrow⟩ :=
    exterior_row_short δ σ T pad Cdata cdata (B+4) tuning.c₀ hδ hδ' (by linarith) hc0
  obtain ⟨Cb, cb, hCb, hcb, Nb, hbad⟩ := bad_row_times δ σ T pad Cdata cdata B tuning.c₀
    (fun N => Crow * logScale N ^ Krow * (radiusR δ N + likelihoodScale δ N * spacingD N)) hδ hδ' hσ hσ' hB
  obtain ⟨Ndom, hdom⟩ := crude_dom δ (max Cdata 0) hδ (le_max_right _ _)
  obtain ⟨γ, hγ, Nexp, hexp⟩ := remaining_exponents δ hδ hδ' (max C₃ 0)
    |tuning.c₁*tuning.c₀*(4*Cdata*Crow+8*Cc)| Cn ⟨le_max_right _ _, abs_nonneg _, hCn0.le⟩ (K₃+Krow+Kn)
  refine ⟨Cb, cb, γ, hCb, hcb, hγ, K₃+Krow+Kn,
    max (max (max Nb Nrow) (max Nc Nn)) (max (max Ndom Nexp) 2), ?_⟩
  intro f hf φ hφ N hN hN2 steps hcard hsteps
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL1 : 1 ≤ logScale N := logScale_ge_one hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hD : 0 < spacingD N := spacingD_pos (by omega)
  have hR : 0 < radiusR δ N := radiusR_pos hN1
  have hℓ0 : 0 ≤ likelihoodScale δ N := by unfold likelihoodScale; positivity
  have hSg0 : 0 ≤ scatterS δ N := by unfold scatterS; positivity
  have hCdata : 0 ≤ Cdata := hf.C_pos.le
  have hpre : ∀ t ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood δ (B+4) 1 (productLaw f t N) G ∧
      ∀ Z ∈ G, ∀ i : Fin N, charge N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ tuning.c₀*spacingD N ≤ ‖(Z i).1-(Z j).1‖ ∧
        ‖(Z i).1-(Z j).1‖ ≤ 2*radiusR δ N), (‖(Z i).1-(Z j).1‖^2)⁻¹ ≤
          Crow * logScale N ^ Krow * (radiusR δ N + likelihoodScale δ N * spacingD N) :=
    fun t ht => hrow f hf N h2 hN2 t ht
  obtain ⟨G, hG1, hG2, hG3⟩ := hbad f hf N h1 hN2 hpre
  refine ⟨G, hG1, hG2, ?_⟩
  intro Z hZ ab habm hstop s S hS
  have hab1 := (hsteps ab habm).1
  have hab2 := (hsteps ab habm).2.1
  have hlen := (hsteps ab habm).2.2
  have hinit : s.initial ∈ goodInitial s.δ s.σ := hG2 hZ
  have hval : s.Valid T pad Cdata cdata :=
    ⟨hN2, hδ, hδ', hσ, hσ', ht, hf, hφ, hinit, hab1, hab2, hlen⟩
  have hsa0 : 0 ≤ s.a := hab1.1
  have hsT : s.b ≤ T := hab2.2
  have hsab : s.a ≤ s.b := hab2.1
  have hε0 : 0 ≤ Real.exp (-likelihoodScale δ N) := (Real.exp_pos _).le
  have hvol : MeasureTheory.volume ((fun u => physical s u) ⁻¹' rowBadSet δ tuning.c₀
      (Crow * logScale N ^ Krow * (radiusR δ N + likelihoodScale δ N * spacingD N)) N ∩ Icc s.a s.b) ≤
      ENNReal.ofReal (Real.exp (-likelihoodScale δ N)) := by
    refine le_trans (measure_mono ?_) (hG3 Z hZ)
    intro u hu
    exact ⟨⟨le_trans hsa0 hu.2.1, le_trans hu.2.2 hstop⟩, hu.1⟩
  have hN4 : (N:ℝ)*(8*Cdata*((coreRadius δ N)⁻¹^2)) ≤ (N:ℝ)^4 := by
    have hKb0 : 0 ≤ (coreRadius δ N)⁻¹^2 := by positivity
    have h8 : 8*Cdata ≤ 8*max Cdata 0 := by linarith [le_max_left Cdata 0]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 hKb0) (Nat.cast_nonneg N))
      (hdom N h5 hN1)
  have hRrow0 : 0 ≤ Crow * logScale N ^ Krow * (radiusR δ N + likelihoodScale δ N * spacingD N) :=
    mul_nonneg (mul_nonneg hCrow0.le (pow_nonneg hL0 _)) (add_nonneg hR.le (mul_nonneg hℓ0 hD.le))
  have hcent : ∀ t ∈ Icc 0 T, (∀ z : Phase, |∫ a, pairScore f (nearForce χ δ σ N) t z a ∂markLaw f t| ≤ Cc*radiusR δ N) ∧
      |∫ a, ∫ b, pairScore f (nearForce χ δ σ N) t a b ∂markLaw f t ∂markLaw f t| ≤ Cc*radiusR δ N :=
    fun t ht => hcentAll f hf N h3 hN2 t ht
  have hbound := step_split_bound δ σ T pad Cdata cdata Cc χ hχ hδ hσ (by linarith) hN1 tuning hc0 f hf s
    hinit hsT hsa0 hsab S
    (Crow * logScale N ^ Krow * (radiusR δ N + likelihoodScale δ N * spacingD N))
    (Real.exp (-likelihoodScale δ N)) hRrow0 hCc0.le hε0 hN4 hcent hvol
  have hnearT := hnear' f hf N h4 hN2 s hval rfl rfl rfl rfl S hS hsT hsab hlen
    (fun t ht => (hcent t ⟨le_trans hsa0 ht.1, le_trans ht.2 hsT⟩).1)
  have hGSO2 : ((N - S.card : ℕ):ℝ) ≤ C₃ * logScale N ^ K₃ * likelihoodScale δ N := hS.2.1
  have hLK3 : logScale N ^ K₃ ≤ logScale N ^ (K₃+Krow+Kn) := pow_le_pow_right₀ hL1 (by omega)
  have hLK3_0 : 0 ≤ logScale N ^ K₃ := pow_nonneg hL0 _
  have hQ : ((N - S.card : ℕ):ℝ) ≤ max C₃ 0 * logScale N ^ (K₃+Krow+Kn) * likelihoodScale δ N := by
    calc ((N - S.card : ℕ):ℝ) ≤ C₃ * logScale N ^ K₃ * likelihoodScale δ N := hGSO2
      _ ≤ max C₃ 0 * logScale N ^ K₃ * likelihoodScale δ N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hLK3_0) hℓ0
      _ ≤ max C₃ 0 * logScale N ^ (K₃+Krow+Kn) * likelihoodScale δ N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLK3 (le_max_right _ _)) hℓ0
  have hQc : ((Sᶜ).card:ℝ) = ((N - S.card : ℕ):ℝ) := by rw [Finset.card_compl, Fintype.card_fin]
  have hW : s.b - s.a ≤ tuning.c₁ * tuning.c₀ * spacingD N := by
    have h := hlen
    unfold stepLength stepSide at h
    linarith
  have hT1 := term1_alg (logScale N) (likelihoodScale δ N) (spacingD N) (radiusR δ N) (s.b - s.a)
    ((Sᶜ).card:ℝ) Cdata Cc Crow (max C₃ 0) (tuning.c₁*tuning.c₀) |tuning.c₁*tuning.c₀*(4*Cdata*Crow+8*Cc)|
    (K₃+Krow+Kn) Krow hL1 hℓ0 hD.le hR.le hCdata hCc0.le hCrow0.le (le_max_right _ _)
    (mul_nonneg hc1.le hc0.le) (by omega) (sub_nonneg.2 hsab) hW (Nat.cast_nonneg _)
    (by rw [hQc]; exact hQ) (le_abs_self _)
  have hZ : 0 ≤ (scatterS δ N)^2 + scatterS δ N*spacingD N + spacingD N*radiusR δ N :=
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hSg0 hD.le)) (mul_nonneg hD.le hR.le)
  have hLkn : logScale N ^ Kn ≤ logScale N ^ (K₃+Krow+Kn) := pow_le_pow_right₀ hL1 (by omega)
  have hT3 := term3_alg (likelihoodScale δ N) ((N - S.card : ℕ):ℝ) Cn (logScale N ^ Kn)
    (logScale N ^ (K₃+Krow+Kn)) (max C₃ 0) _ hℓ0 (Nat.cast_nonneg _) hQ hCn0.le hLkn
    (pow_nonneg hL0 _) hZ
  have hX : (∫ u in Icc s.a s.b, (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              (if (i ∈ S ∧ j ∈ S) ∨ (i ∈ largeLabels tuning (physical s) s.a s.b ∧
                  j ∈ componentLabels (physical s) s.a s.b (stepSide tuning N) i) then 0 else
                centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j)))) =
      ∫ u in Icc s.a s.b, ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if excludedPair tuning s S i j then 0 else centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j)) := by
    congr 1
    funext u
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold excludedPair
    split_ifs <;> first | rfl | tauto
  rw [hX]
  have hexpN := hexp N h6
  refine le_trans hbound ?_
  linarith [hT1, hT3, hnearT, hexpN]

end RepulsiveChaos.RestartRest
