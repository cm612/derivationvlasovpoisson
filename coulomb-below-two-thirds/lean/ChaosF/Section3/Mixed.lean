module

public import ChaosF.Section3.Proofs.DpFinal
public import ChaosF.Section3.Proofs.RfPairs
public import ChaosF.Section3.Proofs.RfTop
public import ChaosF.Section3.Proofs.CpCap
public import ChaosF.Section3.Proofs.MxEnd
public import ChaosF.Section3.Proofs.PeFinal
public import ChaosF.Section3.Proofs.RbFinal
public import ChaosF.Section3.Sparse
public import ChaosF.Section3.Proofs.MkRepsD
public import ChaosF.Section3.Proofs.VelC6
public import ChaosF.Section3.WorkBounds
public import ChaosF.Section3.Proofs.EncCount
public import ChaosF.Section3.MixedDefs

/-! # Part F, Section 3: marks, mixed impulse, and the entries (L2000-3146; nodes F-G17 to F-G28) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S3

open Entries VisitTest

/-- **`ad:result`, `ad:marked`** (L2000-2097): on a prefix the sparse part of the force integral and the number of marked labels outside the launch omissions are `o(k)`. -/
theorem sparse_and_marked (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ mf : ℕ) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t (logScale N ^ mf * D.par.Rflat N) ≤ (N : ℝ) ^ (-c) * D.k ∧
        ((Finset.univ.filter fun j => H.Marked D n t j ∧ j ∉ D.O).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k :=
  ChaosF.Proofs.mk_sparse_and_marked Work.signed_score_bumps Sparse.sparse_part Work.fixed_bounds ζ hζ T pad Cf cf m₀ m₁ mf K CR hK hCR

/-- **The mixed impulse, `II:eq:Y`** (L2098-2491), with `Λ = C L^m`: medium and secondary sources up to their entry (`α = a_*`); primary sources up to individual stops before which the
position error is at most `N^{-c₁} B_g`, for all speeds at `g = c_*`, and for speeds at most `U_{c,2}(g)` at each level `g ≥ c_*` (`α = 2 c_*`). -/
theorem mixed_impulse (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR c₁ : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        let M := fun α : ℝ => C * logScale N ^ m * (D.k * sc eH N * (charge N / D.ε) * sc (α * eP) N / sc eh0 N)
        H.mixed D .medium (H.entry D) (fun _ _ _ => True) t ≤ M aStar ∧ H.mixed D .secondary (H.entry D) (fun _ _ _ => True) t ≤ M aStar ∧
        ∀ (g : ℝ) (stop : Fin N → ℝ), IsLevel N g → cStar ≤ g → (∀ j, 0 ≤ stop j ∧ stop j ≤ H.entry D j) →
          (∀ j, D.kind j = .primary → ∀ u ∈ Icc 0 (min t (stop j)), ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ (N : ℝ) ^ (-c₁) * sc (eB g) N) →
          (g = cStar → H.mixed D .primary stop (fun _ _ _ => True) t ≤ M (2 * cStar)) ∧
          H.mixed D .primary stop (fun u i j => ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ Uc N false g) t ≤ M (2 * cStar) :=
  ChaosF.Proofs.mixed_impulse_final Work.signed_scalar_unif Work.fixed_bounds_unif Work.fixed_bounds Sparse.sparse_part ζ hζ T pad Cf cf m₀ m₁ K CR c₁ hK hCR hc₁

/-- **Velocity centres** (L2492-2532): the velocities observed in the current sets are within `100 R` of the launch velocities of labels already added, or of `o(k)` auxiliary centres. -/
theorem velocity_centres (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR c₁ : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) (hc₁ : 0 < c₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ R : ℝ, (N : ℝ) ^ c₁ * sc eW N ≤ R → R ≤ (N : ℝ) ^ (-c₁) →
        ∃ Q : Finset Pos, (Q.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (∀ q ∈ Q, ‖q‖ ≤ (N : ℝ) ^ m) ∧
          ∀ u ∈ Icc 0 t, ∀ i ∈ H.before D n, H.entry D i ≤ u →
            (∃ q ∈ Q, ‖(D.γ u i).2 - q‖ ≤ 100 * R) ∨ ∃ l ∈ H.before D n, H.entry D l ≤ u ∧ ‖(D.γ u i).2 - (D.γ 0 l).2‖ ≤ 100 * R :=
  ChaosF.Proofs.velocity_centres_of Work.signed_score_bumps ζ hζ T pad Cf cf m₀ m₁ K CR c₁ hK hCR hc₁

/-- **One selected source in a moving box**, `pc:capacity`, on one slab `[u₀, u₀ + a]` (possibly truncated at `t₂`), for unit boxes in the coordinates `((x - (u-u₀) v)/(a w), v/w)`, `w = W`;
the box is given by its centre in these coordinates, and boxes of distinct indices are disjoint. -/
theorem capacity (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ ma : ℕ) :
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ (r : Bool) (g U : ℝ), IsLevel N g → cStar ≤ g → Uc N r g / 2 ≤ U → U ≤ (N : ℝ) ^ 5 →
        ∀ u₀ a t₂ : ℝ, 0 ≤ u₀ → (N : ℝ) ^ (-(ma : ℝ)) ≤ a → a ≤ 2 * sc eH N → t₂ ∈ Icc u₀ (min t (u₀ + a)) →
          ∀ (𝒞 : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ))) (j : (Fin 3 → ℤ) × (Fin 3 → ℤ) → Fin N), (∀ e ∈ 𝒞, D.kind (j e) = .primary) →
            ∑ e ∈ 𝒞, U / (charge N / D.ε) * (∫ u in u₀..(min t₂ (max u₀ (H.entry D (j e)))), ∑ i ∈ (H.cur D u).filter (fun i => D.r u i (j e) ≤ D.bj (j e) ∧
                U / 2 ≤ ‖(D.γ u i).2 - (D.bar u (j e)).2‖ ∧ ‖(D.γ u i).2 - (D.bar u (j e)).2‖ ≤ 2 * U ∧
                ∀ c : Fin 3, ⌊((D.γ u i).1 c - (u - u₀) * (D.γ u i).2 c) / (a * sc eW N)⌋ = e.1 c ∧ ⌊(D.γ u i).2 c / sc eW N⌋ = e.2 c), D.F u i (j e)) ≤
              C * logScale N ^ m * D.k :=
  ChaosF.Proofs.capacity_of Work.signed_scalar_unif ζ hζ T pad Cf cf m₀ m₁ ma

/-- **The weighted tubes, `refine:cap`** (L2610-2780, with the use at L2799-2826): for `r = 1, 2`, a level `g ≥ c_*` and a dyadic speed `U ≥ U_{c,r}/2` there is a finite family of
straight tubes on slabs of length `θ_r/max(1,U)`, of width `K' θ_r W/J_r` and speed `K' U`, with weights of total mass at most `Λ k s² P^{T_r}/min(1,U)`, which dominates on every time interval the
impulse received by every primary label at this speed, using only the tubes visited by its reference in this interval.  For `r = 1` it is `pc:capacity` on each slab. -/
theorem weighted_tubes (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) :
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ C K' : ℝ, 0 < C ∧ 0 < K' ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ (r : Bool) (g : ℝ), IsLevel N g → cStar ≤ g → ∀ l : ℕ, let U := 2 ^ l * (Uc N r g / 2)
        U ≤ (N : ℝ) ^ 5 → ∃ (n' : ℕ) (τ : Fin n' → VisitTest) (ω : Fin n' → ℝ),
          (∀ e, 0 ≤ ω e ∧ (∃ z : Phase, ‖z‖ ≤ (N : ℝ) ^ m ∧ (τ e).path = fun u => (z.1 + u • z.2, z.2)) ∧ 0 ≤ (τ e).start ∧ (τ e).start + (τ e).len ≤ 3 * sc eH N ∧
            (τ e).len = thetaR N r g / max 1 U ∧ (τ e).B = K' * (thetaR N r g * sc eW N / Jr N r g) ∧ (τ e).U = U) ∧
          ∑ e, ω e ≤ C * logScale N ^ m * (D.k * (charge N / D.ε) * sc (Tr r g * eP) N / min 1 U) ∧
          ∀ j, D.kind j = .primary → ∀ t₁ ∈ Icc 0 t, ∀ t₂ ∈ Icc t₁ t, t₂ ≤ H.entry D j →
            H.shellImpulse D U t₁ t₂ j ≤ ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc t₁ t₂, (τ e).Hit D.φ D.t₀ K' u (D.γ 0 j)), ω e :=
  ChaosF.Proofs.weighted_tubes_final Work.signed_scalar_unif Work.fixed_bounds_unif ChaosF.Proofs.rf_pairs_piece ζ hζ T pad Cf cf m₀ m₁

/-- **`pc:bound` and `pc:main`** (L2781-2873): the number of labels reaching `D_g`, and `Y ≪ k min(H, d_s)`, under the outcomes of the sample. -/
theorem reach_bound (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) :
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ Ks c₁ Λ₀ : ℝ, 0 < Ks ∧ 0 < c₁ ∧ 0 < Λ₀ ∧ ∃ 𝒦 : Finset ℝ, (∀ x ∈ 𝒦, 0 < x ∧ x ≤ 1) ∧ ∀ Cs γ : ℝ, 0 < Cs → 0 < γ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m' N₀ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f → SampleTests D m m₀ Ks c₁ (Λ₀ * logScale N ^ m) Cs γ 𝒦 ∅ →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        (∀ g, IsLevel N g → ((H.reach D t g).card : ℝ) ≤ C * logScale N ^ m' * D.k * sc (max (2 * cStar - g) 0 * eP) N) ∧
        H.Y D t ≤ C * logScale N ^ m' * D.k * sc (eD EStar) N ∧ H.Y D t ≤ (N : ℝ) ^ (-c) * D.k * min (sc eH N) (sc eds N) :=
  ChaosF.Proofs.reach_bound_of ζ hζ T pad Cf cf m₀ m₁ (mixed_impulse ζ hζ T pad Cf cf m₀ m₁) (velocity_centres ζ hζ T pad Cf cf m₀ m₁) (weighted_tubes ζ hζ T pad Cf cf m₀ m₁)

/-- **Recipients of impulse from displaced labels, `gg:partners`** (L2874-3082): the primary and medium labels with `C_j ≥ δ°_j + 𝒜_j` at some time before their entry are `o(k)`. -/
theorem displaced_recipients (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) :
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ Ks c₁ Λ₀ : ℝ, 0 < Ks ∧ 0 < c₁ ∧ 0 < Λ₀ ∧ ∃ 𝒦 : Finset ℝ, (∀ x ∈ 𝒦, 0 < x ∧ x ≤ 1) ∧ ∃ 𝒵 : Finset ℝ, (∀ x ∈ 𝒵, 0 < x) ∧ ∀ Cs γ : ℝ, 0 < Cs → 0 < γ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f → SampleTests D m m₀ Ks c₁ (Λ₀ * logScale N ^ m) Cs γ 𝒦 𝒵 →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        ((Finset.univ.filter fun j => D.kind j ≠ .secondary ∧ ∃ u ∈ Icc 0 t, u ≤ H.entry D j ∧ D.δ₀ j + H.Amax D u j ≤ H.Cimp D u j).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k :=
  ChaosF.Proofs.displaced_recipients_of reach_bound ζ hζ T pad Cf cf m₀ m₁

/-- **Entries by the velocity or the impulse rule** (L2838-2860, L3074-3082): outside a set `Ex` of `o(k)` labels each such group, primary, qualifies for one of the second lists at the level `E_*`
relative to the launch velocity of a label added before or to one of `o(k)` auxiliary velocities. -/
theorem push_entries (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) :
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ Ks c₁ Λ₀ : ℝ, 0 < Ks ∧ 0 < c₁ ∧ 0 < Λ₀ ∧ ∃ 𝒦 : Finset ℝ, (∀ x ∈ 𝒦, 0 < x ∧ x ≤ 1) ∧ ∃ 𝒵 : Finset ℝ, (∀ x ∈ 𝒵, 0 < x) ∧ ∀ Cs γ : ℝ, 0 < Cs → 0 < γ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f → SampleTests D m m₀ Ks c₁ (Λ₀ * logScale N ^ m) Cs γ 𝒦 𝒵 →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        ∃ (Ex : Finset (Fin N)) (Aux : Finset Pos) (lists : ℕ → Finset VisitTest), (Ex.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (Aux.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧
          (∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ m) ∧ ForestLists N D.β D.k m Ks (Λ₀ * logScale N ^ m) lists ∧
          ∀ i < H.len, i ≤ n → H.time i ≤ t → H.ByPush D i → D.grp (H.rep i) ⊆ Ex ∨
            ∃ l v, Qualifies D.φ D.t₀ (D.γ 0) EStar Ks (lists l) (D.grp (H.rep i)) v ∧ (v ∈ Aux ∨ ∃ j ∈ H.before D i, v = (D.γ 0 j).2) :=
  ChaosF.Proofs.push_entries_of ζ hζ T pad Cf cf m₀ m₁ (mixed_impulse ζ hζ T pad Cf cf m₀ m₁) (velocity_centres ζ hζ T pad Cf cf m₀ m₁) (weighted_tubes ζ hζ T pad Cf cf m₀ m₁) (displaced_recipients ζ hζ T pad Cf cf m₀ m₁)

/-- **Entries by the encounter rule** (L3083-3118): `o(k)` labels. -/
theorem encounter_entries (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ((H.enteredBy D (H.ByEncounter D) n).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k :=
  ChaosF.Proofs.encounter_entries_of ζ hζ T pad Cf cf m₀ m₁ K CR hK hCR sparse_and_marked

/-- **`groups:conclusion`** (L3119-3146), deterministic form.  `C_a` is the constant of the omitted set (`|O| ≤ C_a p`), independent of the constant `C_*` of `k = ⌈C_* p⌉`, while the tests may depend on `C_*`
except for `m` and for the constant `γ` of the second forest estimate. -/
theorem block_conclusion (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) :
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ Ks c₁ Λ₀ : ℝ, 0 < Ks ∧ 0 < c₁ ∧ 0 < Λ₀ ∧ ∃ 𝒦 : Finset ℝ, (∀ x ∈ 𝒦, 0 < x ∧ x ≤ 1) ∧ ∃ 𝒵 : Finset ℝ, (∀ x ∈ 𝒵, 0 < x) ∧ ∀ Cs γ : ℝ, 0 < Cs → 0 < γ → γ ≤ 4 → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f → SampleTests D m m₀ Ks c₁ (Λ₀ * logScale N ^ m) Cs γ 𝒦 𝒵 →
      (D.O.card : ℝ) ≤ γ / 4 * D.k → ∀ H : Entries N, H.IsHistory D →
        ((H.before D H.len).card : ℝ) ≤ D.k ∧ H.Y D D.tf ≤ (N : ℝ) ^ (-c) * D.k * min (sc eH N) (sc eds N) :=
  ChaosF.Proofs.block_conclusion_of ζ hζ T pad Cf cf m₀ m₁ sparse_and_marked reach_bound push_entries encounter_entries

end S3

end ChaosF
