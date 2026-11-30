import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_95136__k11_aux

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

theorem build_mono_k {ops : α → α → Finset α} {goal : α} {k₁ k₂ : ℕ} {av : Finset α}
    (hle : k₁ ≤ k₂) (h : build ops goal k₁ av) : build ops goal k₂ av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_mono_av {ops : α → α → Finset α} {goal : α} {k : ℕ} {av₁ av₂ : Finset α}
    (hsub : av₁ ⊆ av₂) (h : build ops goal k av₁) : build ops goal k av₂ := by
  induction k generalizing av₁ av₂ with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · exact Or.inl (ih hsub skip)
    · exact Or.inr ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih (Finset.insert_subset_insert z hsub) tail⟩

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

set_option maxRecDepth 100000 in
theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := fun u hu =>
          (Finset.mem_insert.mp (ht (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

theorem live_map {α β : Type} [DecidableEq α] [DecidableEq β]
    {ops1 : α → α → Finset α} {ops2 : β → β → Finset β}
    {g1 : α} {g2 : β} (f : α → β)
    (hinj : Function.Injective f) (hgoal : f g1 = g2)
    (hops : ∀ a b z, z ∈ ops1 a b → f z ∈ ops2 (f a) (f b))
    {k : ℕ} {s : Finset α} (h : live ops1 g1 k s) :
    live ops2 g2 k (s.image f) := by
  induction k generalizing s with
  | zero => change s = {g1} at h; subst h; simp [live, hgoal]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact Or.inl (ih skip)
    · refine Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun he => hab (hinj he), f z, hops a b z hz, ?_, rest.image f, ?_, ?_⟩
      · intro hm
        obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hm
        exact hout (hinj he ▸ hu)
      · simp [Finset.image_insert]
      · simpa [Finset.image_insert] using ih tail

end Live

def ops (n : ℕ) (x y : BitVec n) : List (BitVec n) :=
  [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
abbrev basicOps (n : ℕ) (a b : BitVec n) : Finset (BitVec n) :=
  ((ops n a b).filter (fun z => z != 0 && z != BitVec.allOnes n)).toFinset
def nrm (n : ℕ) (u : BitVec n) : BitVec n := if u.getLsbD 0 then ~~~u else u

theorem ops_swap (n : ℕ) (a b : BitVec n) : basicOps n a b = basicOps n b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

theorem ops_diff_ij {n : ℕ} (i j : ℕ) (hi : i < n) (hj : j < n) (a b z : BitVec n)
    (hz : z ∈ basicOps n a b) (hd : z.getLsbD i ≠ z.getLsbD j) :
    a.getLsbD i ≠ a.getLsbD j ∨ b.getLsbD i ≠ b.getLsbD j := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail; obtain ⟨ha, hb⟩ := fail; apply hd
  rcases hz.1 with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
      decide_eq_true hi, decide_eq_true hj, Bool.true_and, ha, hb]

def dif (n : ℕ) (w : BitVec n) (d : ℕ) : BitVec n := (w ^^^ (w >>> d)) &&& (BitVec.allOnes n >>> d)
def unionDif (n : ℕ) (ws : List (BitVec n)) (d : ℕ) : BitVec n := ws.foldr (fun w s => dif n w d ||| s) 0
def cover (n : ℕ) (jumps : List ℕ) (t : BitVec n) (ws : List (BitVec n)) : Bool :=
  jumps.all fun d => (dif n t d &&& unionDif n ws d) == dif n t d

theorem bit_dif {n : ℕ} {w : BitVec n} {d i : ℕ} (_hi : i < n) :
    (dif n w d).getLsbD i = true ↔ i + d < n ∧ w.getLsbD i ≠ w.getLsbD (i + d) := by
  simp only [dif, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes, Bool.and_eq_true, decide_eq_true_eq, Nat.add_comm d i]
  cases w.getLsbD i <;> cases w.getLsbD (i + d) <;> simp

theorem bit_union (n : ℕ) (ws : List (BitVec n)) (d i : ℕ) :
    (unionDif n ws d).getLsbD i = true ↔ ∃ w ∈ ws, (dif n w d).getLsbD i = true := by
  induction ws with
  | nil => simp [unionDif]
  | cons w ws ih =>
    change (dif n w d ||| unionDif n ws d).getLsbD i = true ↔ _
    simp [ih]

theorem live_cover {n k : ℕ} {jumps : List ℕ} {goal : BitVec n} {ws : List (BitVec n)}
    (h : live (basicOps n) goal k ws.toFinset) : cover n jumps goal ws = true := by
  apply List.all_eq_true.mpr; intro d _
  apply beq_iff_eq.mpr; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and]
  cases hd : (dif n goal d).getLsbD i with
  | false => rfl
  | true =>
    obtain ⟨hj, hne⟩ := (bit_dif hi).mp hd
    obtain ⟨w, hw, hdw⟩ := live_separates (fun u : BitVec n => u.getLsbD i ≠ u.getLsbD (i + d))
      hne (ops_diff_ij i (i + d) hi hj) h
    rw [(bit_union n ws d i).mpr ⟨w, List.mem_toFinset.mp hw, (bit_dif hi).mpr ⟨hj, hdw⟩⟩]; rfl

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧ ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

def keepChoices {α : Type} (a b : α) (r : List α) : List (List α) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {α : Type} [DecidableEq α] {ws r : List α} {a b : α} {needed : Finset α}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext v; simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩; ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩; ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

def sameSet {α : Type} [BEq α] (xs ys : List α) : Bool :=
  xs.all (fun x => ys.contains x) && ys.all (fun y => xs.contains y)

theorem sameSet_sound {α : Type} [DecidableEq α] {xs ys : List α} (h : sameSet xs ys = true) :
    xs.toFinset = ys.toFinset := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  ext a; simp only [List.mem_toFinset]; exact ⟨h.1 a, h.2 a⟩

def actN : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p2 :: ps, n => Nat.bit (Nat.beq (Nat.mod (Nat.div n p2) 2) 1) (actN ps n)

def actB (n : ℕ) (ps : List ℕ) (x : BitVec n) : BitVec n := BitVec.ofNat n (actN ps x.toNat)

theorem mod_div_two_pow_eq_testBit (n p : ℕ) :
    Nat.beq (Nat.mod (Nat.div n (2 ^ p)) 2) 1 = n.testBit p := by
  change Nat.beq (n / 2 ^ p % 2) 1 = n.testBit p
  rw [Nat.testBit_eq_decide_div_mod_eq]
  cases h : n / 2 ^ p % 2 with
  | zero => rfl
  | succ k =>
    have hlt : n / 2 ^ p % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk; rfl

theorem actN_testBit : ∀ (pi ps : List ℕ) (n k : ℕ),
    ps = pi.map (fun p => 2 ^ p) →
    (actN ps n).testBit k = (pi[k]?.map n.testBit).getD false
  | [], _, _, _, rfl => by simp [actN]
  | p :: pi, _, n, 0, rfl => by simp [actN, mod_div_two_pow_eq_testBit]
  | p :: pi, _, n, k + 1, rfl => by
    simp [actN, Nat.testBit_bit_succ, actN_testBit pi (pi.map (fun q => 2 ^ q)) n k rfl]

theorem actB_getLsbD (n : ℕ) (pi : List ℕ) (x : BitVec n) (k : ℕ) (hk : k < n) :
    (actB n (pi.map (fun p => 2 ^ p)) x).getLsbD k = (pi[k]?.map x.getLsbD).getD false := by
  unfold actB
  rw [BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and, actN_testBit pi _ x.toNat k rfl]
  cases pi[k]? <;> rfl

def symValid (n gsize : ℕ) (G_idx G_pow : Array (List ℕ)) (G_inv : Array ℕ) (goal : BitVec n) (g : ℕ) : Bool :=
  let pi := G_idx[g]?.getD []
  let inv := G_idx[G_inv[g]?.getD 0]?.getD []
  let ps := G_pow[g]?.getD []
  Nat.blt (G_inv[g]?.getD 0) gsize &&
  Nat.beq (G_inv[G_inv[g]?.getD 0]?.getD 0) g &&
  Nat.beq pi.length n &&
  Nat.beq inv.length n &&
  (ps == pi.map (fun p => 2 ^ p)) &&
  (actB n ps goal == goal) &&
  (List.range n).all (fun k => match pi[k]? with
    | some p => Nat.blt p n && (inv[p]? == some k)
    | none => false)

theorem actB_spec {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hvalid : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) :
    G_inv[g]?.getD 0 < gsize ∧
    G_inv[G_inv[g]?.getD 0]?.getD 0 = g ∧
    G_pow[g]?.getD [] = (G_idx[g]?.getD []).map (fun p => 2 ^ p) ∧
    actB n (G_pow[g]?.getD []) goal = goal ∧
    (∀ k < n, ∃ p < n, (G_idx[g]?.getD [])[k]? = some p ∧ (G_idx[G_inv[g]?.getD 0]?.getD [])[p]? = some k) := by
  have hv := List.all_eq_true.mp hvalid g (List.mem_range.mpr hg)
  unfold symValid at hv
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, List.all_eq_true, List.mem_range] at hv
  refine ⟨hv.1.1.1.1.1.1, Nat.eq_of_beq_eq_true hv.1.1.1.1.1.2, hv.1.1.2, hv.1.2, fun k hk => ?_⟩
  have h1 := hv.2 k hk
  cases hp : (G_idx[g]?.getD [])[k]? with
  | none => simp [hp] at h1
  | some p =>
    simp only [hp, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h1
    exact ⟨p, h1.1, rfl, h1.2⟩

theorem actB_inv_left {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hv : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) (x : BitVec n) :
    actB n (G_pow[G_inv[g]?.getD 0]?.getD []) (actB n (G_pow[g]?.getD []) x) = x := by
  obtain ⟨hinv_lt, hinv2, hpow, _, _⟩ := actB_spec hv g hg
  obtain ⟨_, _, hpow', _, hpi'⟩ := actB_spec hv (G_inv[g]?.getD 0) hinv_lt
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [hpow', actB_getLsbD n _ _ k hk]
  obtain ⟨p, hp, hkp, hpk⟩ := hpi' k hk
  rw [hinv2] at hpk
  rw [hkp]; simp only [Option.map_some, Option.getD_some]
  rw [hpow, actB_getLsbD n _ _ p hp, hpk]; simp

theorem actB_inj {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hv : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) : Function.Injective (actB n (G_pow[g]?.getD [])) :=
  Function.LeftInverse.injective (actB_inv_left hv g hg)

theorem actB_and {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hv : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) (a b : BitVec n) :
    actB n (G_pow[g]?.getD []) (a &&& b) = actB n (G_pow[g]?.getD []) a &&& actB n (G_pow[g]?.getD []) b := by
  obtain ⟨_, _, hpow, _, hpi⟩ := actB_spec hv g hg
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, hpow, actB_getLsbD n _ _ k hk, actB_getLsbD n _ _ k hk, actB_getLsbD n _ _ k hk]
  obtain ⟨p, _, hkp, _⟩ := hpi k hk
  simp [hkp, BitVec.getLsbD_and]

theorem actB_or {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hv : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) (a b : BitVec n) :
    actB n (G_pow[g]?.getD []) (a ||| b) = actB n (G_pow[g]?.getD []) a ||| actB n (G_pow[g]?.getD []) b := by
  obtain ⟨_, _, hpow, _, hpi⟩ := actB_spec hv g hg
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_or, hpow, actB_getLsbD n _ _ k hk, actB_getLsbD n _ _ k hk, actB_getLsbD n _ _ k hk]
  obtain ⟨p, _, hkp, _⟩ := hpi k hk
  simp [hkp, BitVec.getLsbD_or]

theorem actB_not {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hv : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) (a : BitVec n) :
    actB n (G_pow[g]?.getD []) (~~~a) = ~~~actB n (G_pow[g]?.getD []) a := by
  obtain ⟨_, _, hpow, _, hpi⟩ := actB_spec hv g hg
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_not, hpow, actB_getLsbD n _ _ k hk, actB_getLsbD n _ _ k hk]
  obtain ⟨p, hp, hkp, _⟩ := hpi k hk
  simp [hkp, hk, hp]

theorem actB_zero {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hv : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) : actB n (G_pow[g]?.getD []) 0 = 0 := by
  obtain ⟨_, _, hpow, _, hpi⟩ := actB_spec hv g hg
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [hpow, actB_getLsbD n _ _ k hk]
  obtain ⟨p, _, hkp, _⟩ := hpi k hk
  simp [hkp]

theorem actB_allOnes {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hv : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) : actB n (G_pow[g]?.getD []) (BitVec.allOnes n) = BitVec.allOnes n := by
  obtain ⟨_, _, hpow, _, hpi⟩ := actB_spec hv g hg
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [hpow, actB_getLsbD n _ _ k hk]
  obtain ⟨p, hp, hkp, _⟩ := hpi k hk
  rw [hkp]
  simp only [Option.map_some, Option.getD_some, BitVec.getLsbD_allOnes, hk, hp, decide_true]

theorem actB_ops {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hv : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) (a b z : BitVec n) (hz : z ∈ basicOps n a b) :
    actB n (G_pow[g]?.getD []) z ∈ basicOps n (actB n (G_pow[g]?.getD []) a) (actB n (G_pow[g]?.getD []) b) := by
  simp only [basicOps, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hz ⊢
  refine ⟨?_, fun e => hz.2.1 (actB_inj hv g hg (e.trans (actB_zero hv g hg).symm)),
               fun e => hz.2.2 (actB_inj hv g hg (e.trans (actB_allOnes hv g hg).symm))⟩
  have hz' := hz.1
  simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hz' ⊢
  rcases hz' with rfl | rfl | rfl | rfl
  · left; exact actB_and hv g hg a b
  · right; left; exact actB_or hv g hg a b
  · right; right; left; rw [actB_and hv g hg, actB_not hv g hg]
  · right; right; right; rw [actB_and hv g hg, actB_not hv g hg]

def checkChildP (n k : ℕ) (targets : List (List (BitVec n))) (nxt : List (BitVec n)) : Bool :=
  decide (nxt.length > k) || targets.any (fun t => sameSet nxt t)

def checkStepP (n : ℕ) (jumps : List ℕ) (goal : BitVec n) (k extra : ℕ)
    (targets : List (List (BitVec n))) (a b : BitVec n) (r : List (BitVec n)) : Bool :=
  (ops n a b).all fun w =>
    (w == 0 || w == BitVec.allOnes n || w == a || w == b || r.contains w) ||
    (!cover n jumps goal (w :: r) || checkChildP n k targets (w :: r)) &&
    ((extra == 0) ||
      ((!cover n jumps goal (w :: a :: r) || checkChildP n k targets (w :: a :: r)) &&
       (!cover n jumps goal (w :: b :: r) || checkChildP n k targets (w :: b :: r)))) &&
    ((extra < 2) || !cover n jumps goal (w :: a :: b :: r) || checkChildP n k targets (w :: a :: b :: r))

def checkNodeP (n : ℕ) (jumps : List ℕ) (goal : BitVec n) (gsize : ℕ) (G_pow : Array (List ℕ))
    (k : ℕ) (cur prev : Array (List (BitVec n) × List (ℕ × ℕ))) (i : ℕ) : Bool :=
  match cur[i]? with
  | none => false
  | some (ws, hs) =>
    decide ws.Nodup && !(ws.contains goal) && decide (ws.length ≤ k + 1) &&
    hs.all (fun p => Nat.blt p.1 gsize && Nat.blt p.2 prev.size) &&
    let targets := hs.map (fun p => (prev[p.2]?.getD ([], [])).1.map (actB n (G_pow[p.1]?.getD [])))
    let extra := k + 1 - ws.length
    (pairs ws).all (fun (a, b, r) => checkStepP n jumps goal k extra targets a b r)

def checkBlockP (n : ℕ) (jumps : List ℕ) (goal : BitVec n) (gsize : ℕ) (G_pow : Array (List ℕ))
    (k : ℕ) (cur prev : Array (List (BitVec n) × List (ℕ × ℕ))) (start : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => checkNodeP n jumps goal gsize G_pow k cur prev (start + m) &&
      checkBlockP n jumps goal gsize G_pow k cur prev start m

theorem checkBlockP_at {n gsize k start m : ℕ} {jumps : List ℕ} {goal : BitVec n} {G_pow : Array (List ℕ)}
    {cur prev : Array (List (BitVec n) × List (ℕ × ℕ))}
    (h : checkBlockP n jumps goal gsize G_pow k cur prev start m = true) (j : ℕ) (lo : start ≤ j) (hi : j < start + m) :
    checkNodeP n jumps goal gsize G_pow k cur prev j = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [checkBlockP, Bool.and_eq_true] at h
    by_cases eq : j = start + m
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)

theorem node_sound_P {n gsize k i : ℕ} {jumps : List ℕ} {goal : BitVec n}
    {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ}
    {cur prev : Array (List (BitVec n) × List (ℕ × ℕ))}
    (hk : 0 < k) (hi : i < cur.size)
    (hvalid : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (hprev : ∀ j < prev.size, ¬ live (basicOps n) goal (k - 1) (prev[j]?.getD ([], [])).1.toFinset)
    (hchk : checkNodeP n jumps goal gsize G_pow k cur prev i = true) :
    ¬ live (basicOps n) goal k (cur[i]?.getD ([], [])).1.toFinset := by
  rcases hci : cur[i] with ⟨ws, hs⟩
  have hget : cur[i]? = some (ws, hs) := by rw [Array.getElem?_eq_getElem hi, hci]
  unfold checkNodeP at hchk
  rw [hget] at hchk ⊢
  dsimp only at hchk ⊢
  simp only [Option.getD_some]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, List.all_eq_true, Nat.blt_eq] at hchk
  obtain ⟨⟨⟨⟨hnd, hng⟩, hlen⟩, hhs⟩, hall⟩ := hchk
  let targets := hs.map (fun p => (prev[p.2]?.getD ([], [])).1.map (actB n (G_pow[p.1]?.getD [])))
  have htargets : ∀ t ∈ targets, ¬ live (basicOps n) goal (k - 1) t.toFinset := by
    intro t ht
    obtain ⟨⟨g, c⟩, hmem, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hg, hc⟩ := hhs (g, c) hmem
    intro hlive
    have hinv_lt := (actB_spec hvalid g hg).1
    have hinv_g := (actB_spec hvalid (G_inv[g]?.getD 0) hinv_lt).2.2.2.1
    have himg := live_map (actB n (G_pow[G_inv[g]?.getD 0]?.getD [])) (actB_inj hvalid _ hinv_lt)
      hinv_g (actB_ops hvalid _ hinv_lt) hlive
    have hset : (((prev[c]?.getD ([], [])).1.map (actB n (G_pow[g]?.getD []))).toFinset.image
        (actB n (G_pow[G_inv[g]?.getD 0]?.getD []))) = (prev[c]?.getD ([], [])).1.toFinset := by
      ext u; simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; rwa [actB_inv_left hvalid g hg v]
      · intro hu; exact ⟨actB n (G_pow[g]?.getD []) u, ⟨u, hu, rfl⟩, actB_inv_left hvalid g hg u⟩
    rw [hset] at himg
    exact hprev c hc himg
  intro hlive
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [hk_eq] at hlive
  rcases first_live hlive with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs_eq, tail⟩
  · have hmem : goal ∈ ws.toFinset := done.symm ▸ Finset.mem_singleton_self _
    exact hng (List.mem_toFinset.mp hmem)
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have check_pair {a b : BitVec n} (hpair : (a, b, r) ∈ pairs ws)
        (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed))
        (hop : z ∈ basicOps n a b) : False := by
      obtain ⟨kept, hkept, hnk, hfin⟩ := recover_kept perm hnd hset
      have hznot : z ≠ a ∧ z ≠ b ∧ z ∉ r := by
        refine ⟨fun e => hout (by rw [hset, e]; simp), fun e => hout (by rw [hset, e]; simp), ?_⟩
        intro hr
        exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
      have hznew : z ∉ kept := by
        intro hu; apply hout; rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hndc : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have htail : live (basicOps n) goal (k - 1) (z :: kept).toFinset := by simpa [hfin] using tail
      have hcard := live_card htail
      rw [List.toFinset_card_of_nodup hndc] at hcard
      have hcov : cover n jumps goal (z :: kept) = true := live_cover htail
      have hstep := hall (a, b, r) hpair
      unfold checkStepP at hstep
      dsimp only at hstep
      simp only [basicOps, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hop
      have hw := List.all_eq_true.mp hstep z hop.1
      have hskip : (z == 0 || z == BitVec.allOnes n || z == a || z == b || r.contains z) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.contains_eq_mem, decide_eq_false_iff_not]
        exact ⟨⟨⟨⟨hop.2.1, hop.2.2⟩, hznot.1⟩, hznot.2.1⟩, hznot.2.2⟩
      rw [hskip, Bool.false_or] at hw
      simp only [Bool.and_eq_true] at hw
      have plen := perm.length_eq
      simp only [List.length_cons] at plen
      have close (hc : checkChildP n k targets (z :: kept) = true) : False := by
        unfold checkChildP at hc
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
        rcases hc with hgt | ⟨t, ht, hss⟩
        · omega
        · rw [sameSet_sound hss] at htail
          exact htargets t ht htail
      simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hkept
      rcases hkept with hkr | rfl | rfl | rfl
      · subst kept
        have h1 := hw.1.1
        rw [hcov] at h1; simp only [Bool.not_true, Bool.false_or] at h1
        exact close h1
      · have h1 := hw.1.2
        have hex : k + 1 - ws.length ≠ 0 := by simp only [List.length_cons] at hcard; omega
        simp only [beq_eq_false_iff_ne.mpr hex, Bool.false_or, Bool.and_eq_true] at h1
        have h2 := h1.1
        rw [hcov] at h2; simp only [Bool.not_true, Bool.false_or] at h2
        exact close h2
      · have h1 := hw.1.2
        have hex : k + 1 - ws.length ≠ 0 := by simp only [List.length_cons] at hcard; omega
        simp only [beq_eq_false_iff_ne.mpr hex, Bool.false_or, Bool.and_eq_true] at h1
        have h2 := h1.2
        rw [hcov] at h2; simp only [Bool.not_true, Bool.false_or] at h2
        exact close h2
      · have h1 := hw.2
        have hex : ¬ (k + 1 - ws.length < 2) := by simp only [List.length_cons] at hcard; omega
        simp only [decide_eq_false hex, Bool.false_or] at h1
        rw [hcov] at h1; simp only [Bool.not_true, Bool.false_or] at h1
        exact close h1
    rcases hm with direct | swap
    · exact check_pair direct hp hs_eq hz
    · exact check_pair swap (hp.trans (.swap _ _ _)) (by rw [hs_eq, Finset.insert_comm]) (ops_swap n a b ▸ hz)

theorem level_sound_P {n gsize k : ℕ} {jumps : List ℕ} {goal : BitVec n}
    {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ}
    {cur prev : Array (List (BitVec n) × List (ℕ × ℕ))}
    (hk : 0 < k)
    (hvalid : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (hprev : ∀ j < prev.size, ¬ live (basicOps n) goal (k - 1) (prev[j]?.getD ([], [])).1.toFinset)
    (hblk : ∀ i < cur.size, checkNodeP n jumps goal gsize G_pow k cur prev i = true) :
    ∀ i < cur.size, ¬ live (basicOps n) goal k (cur[i]?.getD ([], [])).1.toFinset :=
  fun i hi => node_sound_P hk hi hvalid hprev (hblk i hi)

theorem no_build_of_top {n gsize k rg : ℕ} {jumps : List ℕ} {goal : BitVec n}
    {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {rows top_ws : List (BitVec n)}
    (hvalid : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (hrg : rg < gsize)
    (hsub : rows.sublists.filter (fun ws => cover n jumps goal ws) = [rows])
    (hmatch : sameSet (rows.map (actB n (G_pow[rg]?.getD []))) top_ws = true)
    (hdead : ¬ live (basicOps n) goal k top_ws.toFinset) :
    ¬ build (basicOps n) goal k rows.toFinset := by
  intro hb
  obtain ⟨s, hs, hl⟩ := compress hb
  let ws := rows.filter (· ∈ s)
  have hsubl : ws.Sublist rows := List.filter_sublist
  have heq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hcov : cover n jumps goal ws = true := live_cover (heq.symm ▸ hl)
  have hmem : ws ∈ rows.sublists.filter (fun zs => cover n jumps goal zs) :=
    List.mem_filter.mpr ⟨List.mem_sublists.mpr hsubl, hcov⟩
  rw [hsub, List.mem_singleton] at hmem
  have hs_eq : s = rows.toFinset := by rw [← heq, hmem]
  have hl_rows : live (basicOps n) goal k rows.toFinset := hs_eq ▸ hl
  have hrg_g := (actB_spec hvalid rg hrg).2.2.2.1
  have hrot := live_map (actB n (G_pow[rg]?.getD [])) (actB_inj hvalid rg hrg) hrg_g (actB_ops hvalid rg hrg) hl_rows
  have himg : rows.toFinset.image (actB n (G_pow[rg]?.getD [])) =
      (rows.map (actB n (G_pow[rg]?.getD []))).toFinset := by
    ext u; simp [List.mem_map]
  rw [himg, sameSet_sound hmatch] at hrot
  exact hdead hrot
def jumps6 : List ℕ := [1,2,4,8,16,32]

def jumps7 : List ℕ := [1,2,4,8,16,32,64]

def rows6 : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def projN {m : ℕ} : List ℕ → BitVec m → ℕ
  | [], _ => 0
  | idx :: idxs, w => Nat.bit (w.getLsbD idx) (projN idxs w)

theorem projN_testBit {m : ℕ} : ∀ (idxs : List ℕ) (w : BitVec m) (k : ℕ),
    (projN idxs w).testBit k = (idxs[k]?.map w.getLsbD).getD false
  | [], _, _ => by simp [projN]
  | idx :: idxs, w, 0 => by simp [projN]
  | idx :: idxs, w, k + 1 => by simp [projN, Nat.testBit_bit_succ, projN_testBit idxs w k]

def projB (n : ℕ) {m : ℕ} (idxs : List ℕ) (w : BitVec m) : BitVec n := BitVec.ofNat n (projN idxs w)
def projS (n : ℕ) {m : ℕ} (idxs : List ℕ) (w : BitVec m) : BitVec n := nrm n (projB n idxs w)

theorem projB_getLsbD (n : ℕ) {m : ℕ} (idxs : List ℕ) (w : BitVec m) (k : ℕ) (hk : k < n) :
    (projB n idxs w).getLsbD k = (idxs[k]?.map w.getLsbD).getD false := by
  unfold projB; rw [BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and, projN_testBit]

theorem projB_and (n : ℕ) {m : ℕ} (idxs : List ℕ) (a b : BitVec m) :
    projB n idxs (a &&& b) = projB n idxs a &&& projB n idxs b := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, projB_getLsbD n _ _ k hk, projB_getLsbD n _ _ k hk, projB_getLsbD n _ _ k hk]
  cases idxs[k]? <;> simp [BitVec.getLsbD_and]

theorem projB_or (n : ℕ) {m : ℕ} (idxs : List ℕ) (a b : BitVec m) :
    projB n idxs (a ||| b) = projB n idxs a ||| projB n idxs b := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_or, projB_getLsbD n _ _ k hk, projB_getLsbD n _ _ k hk, projB_getLsbD n _ _ k hk]
  cases idxs[k]? <;> simp [BitVec.getLsbD_or]

theorem projB_not (n : ℕ) {m : ℕ} (idxs : List ℕ) (hlen : idxs.length = n) (hlt : ∀ idx ∈ idxs, idx < m) (a : BitVec m) :
    projB n idxs (~~~a) = ~~~projB n idxs a := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_not, projB_getLsbD n _ _ k hk, projB_getLsbD n _ _ k hk]
  have hk' : k < idxs.length := by omega
  rw [List.getElem?_eq_getElem hk']
  have hmem := hlt idxs[k] (List.getElem_mem hk')
  simp [hk, hmem]

theorem projB_zero (n : ℕ) {m : ℕ} (idxs : List ℕ) : projB n idxs (0 : BitVec m) = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [projB_getLsbD n _ _ k hk]; cases idxs[k]? <;> simp

theorem projB_mask (n : ℕ) {m : ℕ} (idxs : List ℕ) (mask : BitVec m)
    (hm : ∀ idx ∈ idxs, mask.getLsbD idx = true) (w : BitVec m) :
    projB n idxs (w &&& mask) = projB n idxs w := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [projB_getLsbD n _ _ k hk, projB_getLsbD n _ _ k hk]
  cases h : idxs[k]? with
  | none => rfl
  | some idx =>
    have hmem : idx ∈ idxs := List.mem_of_getElem? h
    simp [BitVec.getLsbD_and, hm idx hmem]

theorem nrm_bit0 (n : ℕ) (hn : 0 < n) (u : BitVec n) : (nrm n u).getLsbD 0 = false := by
  unfold nrm
  cases h : u.getLsbD 0
  · simp only [Bool.false_eq_true, ite_false, h]
  · simp only [ite_true, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, h, Bool.not_true]

theorem projS_ne_allOnes (n : ℕ) (hn : 0 < n) {m : ℕ} (idxs : List ℕ) (w : BitVec m) :
    projS n idxs w ≠ BitVec.allOnes n := by
  intro h
  have := nrm_bit0 n hn (projB n idxs w)
  change (projS n idxs w).getLsbD 0 = false at this
  rw [h, BitVec.getLsbD_allOnes, decide_eq_true hn] at this
  exact Bool.noConfusion this

theorem nrm_zero (n : ℕ) : nrm n 0 = 0 := by unfold nrm; simp
theorem projS_zero (n : ℕ) {m : ℕ} (idxs : List ℕ) : projS n idxs (0 : BitVec m) = 0 := by
  unfold projS; rw [projB_zero, nrm_zero]
theorem projS_mask (n : ℕ) {m : ℕ} (idxs : List ℕ) (mask : BitVec m)
    (hm : ∀ idx ∈ idxs, mask.getLsbD idx = true) (w : BitVec m) :
    projS n idxs (w &&& mask) = projS n idxs w := by
  unfold projS; rw [projB_mask n idxs mask hm w]

theorem nrm_neg (n : ℕ) (hn : 0 < n) (u : BitVec n) : nrm n (~~~u) = nrm n u := by
  unfold nrm
  cases h : u.getLsbD 0
  · have h1 : (~~~u).getLsbD 0 = true := by
      simp only [BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, h, Bool.not_false]
    rw [h1]; simp only [ite_true, ite_false, Bool.false_eq_true, BitVec.not_not]
  · have h1 : (~~~u).getLsbD 0 = false := by
      simp only [BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, h, Bool.not_true]
    rw [h1]; simp only [ite_true, ite_false, Bool.false_eq_true]

theorem projS_not (n : ℕ) (hn : 0 < n) {m : ℕ} (idxs : List ℕ) (hlen : idxs.length = n)
    (hlt : ∀ idx ∈ idxs, idx < m) (w : BitVec m) :
    projS n idxs (~~~w) = projS n idxs w := by
  unfold projS; rw [projB_not n idxs hlen hlt w, nrm_neg n hn]

theorem nrm_ops (n : ℕ) (hn : 0 < n) (x y z : BitVec n) (hx : x.getLsbD 0 = false) (hy : y.getLsbD 0 = false)
    (hz : z ∈ ops n x y ∨ z ∈ ops n (~~~x) y ∨ z ∈ ops n x (~~~y) ∨ z ∈ ops n (~~~x) (~~~y)) :
    nrm n z ∈ ops n x y := by
  have nrm_f (u : BitVec n) (hu : u.getLsbD 0 = false) : nrm n u = u := by
    unfold nrm; simp only [hu, Bool.false_eq_true, ite_false]
  have nrm_t (u : BitVec n) (hu : u.getLsbD 0 = true) : nrm n u = ~~~u := by
    unfold nrm; simp only [hu, ite_true]
  have b_eq (u v : BitVec n) (h : ∀ i < n, u.getLsbD i = v.getLsbD i) : u = v := BitVec.eq_of_getLsbD_eq h
  simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
  rcases hz with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · left; exact nrm_f _ (by simp only [BitVec.getLsbD_and, hx, hy, Bool.and_false])
  · right; left; exact nrm_f _ (by simp only [BitVec.getLsbD_or, hx, hy, Bool.or_false])
  · right; right; left; exact nrm_f _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.false_and])
  · right; right; right; exact nrm_f _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.false_and])
  · right; right; right
    rw [nrm_f _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.and_false])]
    exact BitVec.and_comm ..
  · right; right; left
    rw [nrm_t _ (by simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.not_false, Bool.true_or])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · right; left
    rw [nrm_t _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, hx, hy, Bool.not_false, Bool.and_true])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · left
    rw [nrm_f _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.false_and])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · right; right; left
    exact nrm_f _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.false_and])
  · right; right; right
    rw [nrm_t _ (by simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.not_false, Bool.or_true])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · left
    rw [nrm_f _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.false_and])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · right; left
    rw [nrm_t _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, hx, hy, Bool.not_false, Bool.and_true])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · right; left
    rw [nrm_t _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, hx, hy, Bool.not_false, Bool.and_true])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · left
    rw [nrm_t _ (by simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.not_false, Bool.true_or])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · right; right; right
    rw [nrm_f _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.not_false, Bool.not_true, Bool.and_false])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · right; right; left
    rw [nrm_f _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.not_false, Bool.not_true, Bool.and_false])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem projS_ops (n : ℕ) (hn : 0 < n) {m : ℕ} (idxs : List ℕ) (hlen : idxs.length = n)
    (hlt : ∀ idx ∈ idxs, idx < m) (a b z : BitVec m) (hz : z ∈ ops m a b) :
    projS n idxs z ∈ ops n (projS n idxs a) (projS n idxs b) := by
  have hrest : projB n idxs z ∈ ops n (projB n idxs a) (projB n idxs b) := by
    simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl
    · left; exact projB_and n idxs a b
    · right; left; exact projB_or n idxs a b
    · right; right; left; rw [projB_and, projB_not n idxs hlen hlt]
    · right; right; right; rw [projB_and, projB_not n idxs hlen hlt]
  apply nrm_ops n hn (projS n idxs a) (projS n idxs b) (projB n idxs z) (nrm_bit0 n hn _) (nrm_bit0 n hn _)
  unfold projS nrm
  cases ha : (projB n idxs a).getLsbD 0 <;> cases hb : (projB n idxs b).getLsbD 0 <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, BitVec.not_not]
  · exact Or.inl hrest
  · exact Or.inr (Or.inr (Or.inl hrest))
  · exact Or.inr (Or.inl hrest)
  · exact Or.inr (Or.inr (Or.inr hrest))

theorem ops_zero_left (n : ℕ) (y : BitVec n) : ∀ w ∈ ops n 0 y, w = 0 ∨ w = y := by
  intro w hw; simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · left; exact BitVec.zero_and
  · right; exact BitVec.zero_or
  · left; exact BitVec.zero_and
  · right; rw [show ~~~(0 : BitVec n) = BitVec.allOnes n from BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi], BitVec.and_allOnes]

theorem ops_zero_right (n : ℕ) (x : BitVec n) : ∀ w ∈ ops n x 0, w = 0 ∨ w = x := by
  intro w hw; simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · left; exact BitVec.and_zero
  · right; exact BitVec.or_zero
  · right; rw [show ~~~(0 : BitVec n) = BitVec.allOnes n from BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi], BitVec.and_allOnes]
  · left; exact BitVec.zero_and

theorem ops_self (n : ℕ) (x : BitVec n) : ∀ w ∈ ops n x x, w = 0 ∨ w = x := by
  intro w hw; simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · right; exact BitVec.and_self
  · right; exact BitVec.or_self
  · left; exact BitVec.and_not_self x
  · left; exact BitVec.and_not_self x

def zCount {m n : ℕ} (f : BitVec m → BitVec n) (s : Finset (BitVec m)) : ℕ :=
  (s.filter (fun w => f w = 0)).card
def nonZeroImg {m n : ℕ} (f : BitVec m → BitVec n) (s : Finset (BitVec m)) : Finset (BitVec n) :=
  (s.image f).erase 0

set_option maxRecDepth 100000 in
theorem live_restrict {m n : ℕ} (hn : 0 < n) (idxs : List ℕ) (hlen : idxs.length = n)
    (hlt : ∀ idx ∈ idxs, idx < m) {opsM : BitVec m → BitVec m → Finset (BitVec m)}
    (hopsM : ∀ a b z, z ∈ opsM a b → z ∈ ops m a b)
    {g : BitVec m} {goalN : BitVec n} (hg : projS n idxs g = goalN) (hgnz : goalN ≠ 0)
    {k : ℕ} {s : Finset (BitVec m)} (h : live opsM g k s) :
    build (basicOps n) goalN (k - zCount (projS n idxs) s) (nonZeroImg (projS n idxs) s) := by
  let f : BitVec m → BitVec n := projS n idxs
  change build (basicOps n) goalN (k - zCount f s) (nonZeroImg f s)
  induction k generalizing s with
  | zero =>
    change s = {g} at h; subst h
    have hzc : zCount f {g} = 0 := by
      unfold zCount; rw [Finset.filter_singleton, if_neg (by change projS n idxs g ≠ 0; rw [hg]; exact hgnz)]; rfl
    rw [hzc]; change goalN ∈ nonZeroImg f {g}
    exact Finset.mem_erase.mpr ⟨hgnz, Finset.mem_image.mpr ⟨g, Finset.mem_singleton_self g, hg⟩⟩
  | succ k ih =>
    have hsc := live_card h
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs_eq, tail⟩
    · exact build_mono_k (by omega) (ih skip)
    · have htail := ih tail
      have hz_ops : f z ∈ ops n (f a) (f b) := projS_ops n hn idxs hlen hlt a b z (hopsM a b z hz)
      have hsub_rest : nonZeroImg f rest ⊆ nonZeroImg f s := by
        intro u hu; simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image] at hu ⊢
        obtain ⟨hne, v, hv, rfl⟩ := hu; exact ⟨hne, v, by rw [hs_eq]; simp [hv], rfl⟩
      have hcard_rest : zCount f rest ≤ zCount f (insert z rest) := by
        unfold zCount; exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert z rest))
      by_cases hza : f a = 0
      · have hzb_or := ops_zero_left n (f b) (f z) (hza ▸ hz_ops)
        have hsub : nonZeroImg f (insert z rest) ⊆ nonZeroImg f s := by
          intro u hu; simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, Finset.mem_insert] at hu ⊢
          obtain ⟨hne, v, rfl | hv, rfl⟩ := hu
          · rcases hzb_or with h0 | h1; exact (hne h0).elim; exact ⟨hne, b, hb, h1.symm⟩
          · exact ⟨hne, v, by rw [hs_eq]; simp [hv], rfl⟩
        have hm : zCount f s ≤ zCount f (insert z rest) + 1 := by
          by_cases hzb : f b = 0
          · have hzz : f z = 0 := by rcases hzb_or with h0 | h1; exact h0; exact h1.trans hzb
            have hz_nr : z ∉ rest := fun hm => hout (by rw [hs_eq]; simp [hm])
            have h1 : zCount f (insert z rest) = zCount f rest + 1 := by
              unfold zCount; rw [Finset.filter_insert, if_pos hzz, Finset.card_insert_of_notMem (by simp [hz_nr])]
            have h2 : zCount f s ≤ zCount f rest + 2 := by
              unfold zCount; rw [hs_eq, Finset.filter_insert, Finset.filter_insert, if_pos hzb, if_pos hza]
              have hc1 := Finset.card_insert_le a (insert b (rest.filter (fun w => f w = 0)))
              have hc2 := Finset.card_insert_le b (rest.filter (fun w => f w = 0))
              omega
            omega
          · have h2 : zCount f s ≤ zCount f rest + 1 := by
              unfold zCount; rw [hs_eq, Finset.filter_insert, Finset.filter_insert, if_neg hzb, if_pos hza]
              exact Finset.card_insert_le a (rest.filter (fun w => f w = 0))
            omega
        exact build_mono_k (by omega) (build_mono_av hsub htail)
      · by_cases hzb : f b = 0
        · have hza_or := ops_zero_right n (f a) (f z) (hzb ▸ hz_ops)
          have hsub : nonZeroImg f (insert z rest) ⊆ nonZeroImg f s := by
            intro u hu; simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, Finset.mem_insert] at hu ⊢
            obtain ⟨hne, v, rfl | hv, rfl⟩ := hu
            · rcases hza_or with h0 | h1; exact (hne h0).elim; exact ⟨hne, a, ha, h1.symm⟩
            · exact ⟨hne, v, by rw [hs_eq]; simp [hv], rfl⟩
          have hm : zCount f s ≤ zCount f (insert z rest) + 1 := by
            have h2 : zCount f s ≤ zCount f rest + 1 := by
              unfold zCount; rw [hs_eq, Finset.filter_insert, Finset.filter_insert, if_pos hzb, if_neg hza]
              exact Finset.card_insert_le b (rest.filter (fun w => f w = 0))
            omega
          exact build_mono_k (by omega) (build_mono_av hsub htail)
        · have hzc_eq : zCount f s = zCount f rest := by
            unfold zCount; rw [hs_eq, Finset.filter_insert, Finset.filter_insert, if_neg hzb, if_neg hza]
          have hzc_le : zCount f s ≤ k := by
            have hsubf : insert a (insert b (s.filter (fun w => f w = 0))) ⊆ s := by
              intro u hu
              rcases Finset.mem_insert.mp hu with rfl | hu
              · exact ha
              · rcases Finset.mem_insert.mp hu with rfl | hu
                · exact hb
                · exact (Finset.mem_filter.mp hu).1
            have han : a ∉ insert b (s.filter (fun w => f w = 0)) := by
              simp only [Finset.mem_insert, Finset.mem_filter, not_or]; exact ⟨hab, fun h => hza h.2⟩
            have hbn : b ∉ s.filter (fun w => f w = 0) := by
              simp only [Finset.mem_filter]; exact fun h => hzb h.2
            have hle := Finset.card_le_card hsubf
            rw [Finset.card_insert_of_notMem han, Finset.card_insert_of_notMem hbn] at hle
            unfold zCount; omega
          by_cases hzz : f z = 0
          · have hsub : nonZeroImg f (insert z rest) ⊆ nonZeroImg f s := by
              intro u hu; simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, Finset.mem_insert] at hu ⊢
              obtain ⟨hne, v, rfl | hv, rfl⟩ := hu
              · exact (hne hzz).elim
              · exact ⟨hne, v, by rw [hs_eq]; simp [hv], rfl⟩
            exact build_mono_k (by omega) (build_mono_av hsub htail)
          · by_cases heqab : f a = f b
            · have hsame := ops_self n (f a) (f z) (heqab ▸ hz_ops)
              have hsub : nonZeroImg f (insert z rest) ⊆ nonZeroImg f s := by
                intro u hu; simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, Finset.mem_insert] at hu ⊢
                obtain ⟨hne, v, rfl | hv, rfl⟩ := hu
                · rcases hsame with h0 | h1; exact (hne h0).elim; exact ⟨hne, a, ha, h1.symm⟩
                · exact ⟨hne, v, by rw [hs_eq]; simp [hv], rfl⟩
              exact build_mono_k (by omega) (build_mono_av hsub htail)
            · have hstep : build (basicOps n) goalN ((k - zCount f (insert z rest)) + 1) (nonZeroImg f s) := by
                refine Or.inr ⟨f a, ?_, f b, ?_, heqab, f z, ?_, ?_⟩
                · exact Finset.mem_erase.mpr ⟨hza, Finset.mem_image_of_mem f ha⟩
                · exact Finset.mem_erase.mpr ⟨hzb, Finset.mem_image_of_mem f hb⟩
                · simp only [basicOps, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
                  exact ⟨hz_ops, hzz, projS_ne_allOnes n hn idxs z⟩
                · apply build_mono_av _ htail
                  intro u hu; simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, Finset.mem_insert] at hu
                  obtain ⟨hne, v, rfl | hv, rfl⟩ := hu
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (hsub_rest (Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem f hv⟩))
              exact build_mono_k (by omega) hstep

def w128 (hi lo : ℕ) : BitVec 128 := BitVec.ofNat 128 (hi * 2 ^ 64 + lo)

def x6w : BitVec 128 := w128 0xffffffffffffffff 0

def x0w : BitVec 128 := w128 0xaaaaaaaaaaaaaaaa 0xaaaaaaaaaaaaaaaa
def x1w : BitVec 128 := w128 0xcccccccccccccccc 0xcccccccccccccccc
def x2w : BitVec 128 := w128 0xf0f0f0f0f0f0f0f0 0xf0f0f0f0f0f0f0f0
def x3w : BitVec 128 := w128 0xff00ff00ff00ff00 0xff00ff00ff00ff00
def x4w : BitVec 128 := w128 0xffff0000ffff0000 0xffff0000ffff0000
def x5w : BitVec 128 := w128 0xffffffff00000000 0xffffffff00000000

def rows7 : List (BitVec 128) := [x0w, x1w, x2w, x3w, x4w, x5w, x6w]

def goal7 : BitVec 128 := w128 0xeaeaeaaaeaeaeaa8 0xeaaaeaaaeaaaeaa8

def idxOf (c : Bool) : List ℕ := if c then (List.range 64).map (· + 64) else List.range 64

theorem idxOf_len (c : Bool) : (idxOf c).length = 64 := by
  cases c <;> simp [idxOf]

theorem idxOf_lt (c : Bool) : ∀ i ∈ idxOf c, i < 128 := by
  cases c <;> intro i hi <;> simp [idxOf] at hi <;> omega

def Indep (w : BitVec 128) : Prop := projB 64 (idxOf false) w = projB 64 (idxOf true) w

theorem indep_ops {a b z : BitVec 128} (ha : Indep a) (hb : Indep b) (hz : z ∈ ops 128 a b) :
    Indep z := by
  unfold Indep at *
  have nf := projB_not 64 (idxOf false) (idxOf_len false) (idxOf_lt false)
  have nt := projB_not 64 (idxOf true) (idxOf_len true) (idxOf_lt true)
  simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [projB_and, projB_and, ha, hb]
  · rw [projB_or, projB_or, ha, hb]
  · rw [projB_and, projB_and, nf, nt, ha, hb]
  · rw [projB_and, projB_and, nf, nt, ha, hb]

set_option maxHeartbeats 0 in
theorem x6_lo : projB 64 (idxOf false) x6w = 0 := by decide +kernel
set_option maxHeartbeats 0 in
theorem x6_hi : projB 64 (idxOf true) x6w = BitVec.allOnes 64 := by decide +kernel

set_option maxHeartbeats 0 in
theorem nrm_allOnes64 : nrm 64 (BitVec.allOnes 64) = 0 := by decide +kernel

theorem zero_choice (y z : BitVec 128) (hz : z ∈ ops 128 x6w y ∨ z ∈ ops 128 y x6w) :
    projS 64 (idxOf false) z = 0 ∨ projS 64 (idxOf true) z = 0 := by
  have nf := projB_not 64 (idxOf false) (idxOf_len false) (idxOf_lt false)
  have nt := projB_not 64 (idxOf true) (idxOf_len true) (idxOf_lt true)
  have z1 : ∀ u : BitVec 64, BitVec.allOnes 64 ||| u = BitVec.allOnes 64 := fun _ => BitVec.allOnes_or
  have z2 : ∀ u : BitVec 64, u ||| BitVec.allOnes 64 = BitVec.allOnes 64 := fun _ => BitVec.or_allOnes
  have z3 : ∀ u : BitVec 64, u &&& ~~~BitVec.allOnes 64 = 0 := fun u => by
    rw [BitVec.not_allOnes]; exact BitVec.and_zero
  have za : ∀ u : BitVec 64, (0 : BitVec 64) &&& u = 0 := fun _ => BitVec.zero_and
  have az : ∀ u : BitVec 64, u &&& (0 : BitVec 64) = 0 := fun _ => BitVec.and_zero
  unfold projS
  simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · left; rw [projB_and, x6_lo, za, nrm_zero]
  · right; rw [projB_or, x6_hi, z1, nrm_allOnes64]
  · left; rw [projB_and, x6_lo, za, nrm_zero]
  · right; rw [projB_and, nt, x6_hi, z3, nrm_zero]
  · left; rw [projB_and, x6_lo, az, nrm_zero]
  · right; rw [projB_or, x6_hi, z2, nrm_allOnes64]
  · right; rw [projB_and, nt, x6_hi, z3, nrm_zero]
  · left; rw [projB_and, x6_lo, za, nrm_zero]

theorem proj_step {m n : ℕ} (hn : 0 < n) (idxs : List ℕ) (hlen : idxs.length = n)
    (hlt : ∀ idx ∈ idxs, idx < m) {g : BitVec n} {j : ℕ} {S rest : Finset (BitVec m)}
    {a b z : BitVec m} (ha : a ∈ S) (hb : b ∈ S) (hz : z ∈ ops m a b) (hsub : rest ⊆ S)
    (h : build (basicOps n) g j (nonZeroImg (projS n idxs) (insert z rest))) :
    build (basicOps n) g (j + 1) (nonZeroImg (projS n idxs) S) := by
  let f : BitVec m → BitVec n := projS n idxs
  change build (basicOps n) g j (nonZeroImg f (insert z rest)) at h
  change build (basicOps n) g (j + 1) (nonZeroImg f S)
  have hfz : f z ∈ ops n (f a) (f b) := projS_ops n hn idxs hlen hlt a b z hz
  have mem {v : BitVec m} (hv : v ∈ S) (h0 : f v ≠ 0) : f v ∈ nonZeroImg f S :=
    Finset.mem_erase.mpr ⟨h0, Finset.mem_image_of_mem f hv⟩
  have hrest : ∀ u ∈ nonZeroImg f (insert z rest), u = f z ∨ u ∈ nonZeroImg f S := by
    intro u hu
    simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, Finset.mem_insert] at hu
    obtain ⟨hne, v, rfl | hv, rfl⟩ := hu
    · exact Or.inl rfl
    · exact Or.inr (mem (hsub hv) hne)
  by_cases hold : f z = 0 ∨ f z ∈ nonZeroImg f S
  · apply build_mono_k (Nat.le_succ j)
    apply build_mono_av _ h
    intro u hu
    rcases hrest u hu with rfl | hu'
    · rcases hold with h0 | hin
      · exact absurd h0 (Finset.mem_erase.mp hu).1
      · exact hin
    · exact hu'
  · push_neg at hold
    obtain ⟨hz0, hzS⟩ := hold
    have ha0 : f a ≠ 0 := by
      intro h0
      rcases ops_zero_left n (f b) (f z) (h0 ▸ hfz) with e | e
      · exact hz0 e
      · exact hzS (e ▸ mem hb (e ▸ hz0))
    have hb0 : f b ≠ 0 := by
      intro h0
      rcases ops_zero_right n (f a) (f z) (h0 ▸ hfz) with e | e
      · exact hz0 e
      · exact hzS (e ▸ mem ha (e ▸ hz0))
    have hab : f a ≠ f b := by
      intro e
      rcases ops_self n (f a) (f z) (by rw [e] at hfz ⊢; exact hfz) with e' | e'
      · exact hz0 e'
      · exact hzS (e' ▸ mem ha ha0)
    refine Or.inr ⟨f a, mem ha ha0, f b, mem hb hb0, hab, f z, ?_, ?_⟩
    · simp only [basicOps, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
      exact ⟨hfz, hz0, projS_ne_allOnes n hn idxs z⟩
    · apply build_mono_av _ h
      intro u hu
      rcases hrest u hu with rfl | hu'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hu'

set_option maxHeartbeats 0 in
theorem goal7_ne_x6 : goal7 ≠ x6w := by decide +kernel
set_option maxHeartbeats 0 in
theorem goal7_cut_ne (c : Bool) : projS 64 (idxOf c) goal7 ≠ 0 := by cases c <;> decide +kernel

theorem ge_main : ∀ (k : ℕ) (S : Finset (BitVec 128)), x6w ∈ S → (∀ w ∈ S, w ≠ x6w → Indep w) →
    live (basicOps 128) goal7 k S →
    ∃ c : Bool, ∃ j, j + 2 ≤ k ∧
      build (basicOps 64) (projS 64 (idxOf c) goal7) j (nonZeroImg (projS 64 (idxOf c)) S) := by
  intro k
  induction k with
  | zero =>
    intro S hx _ hl
    change S = {goal7} at hl
    subst hl
    exact absurd (Finset.mem_singleton.mp hx).symm goal7_ne_x6
  | succ k ih =>
    intro S hx hind hl
    rcases hl with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs_eq, tail⟩
    · obtain ⟨c, j, hj, hbd⟩ := ih S hx hind skip
      exact ⟨c, j, by omega, hbd⟩
    · have hzops : z ∈ ops 128 a b := (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
      have hrestS : rest ⊆ S := by
        intro u hu; rw [hs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
      by_cases hxab : a = x6w ∨ b = x6w
      · have hz2 : z ∈ ops 128 x6w b ∨ z ∈ ops 128 a x6w := by
          rcases hxab with rfl | rfl
          · exact Or.inl hzops
          · exact Or.inr hzops
        obtain ⟨c, hc⟩ : ∃ c : Bool, projS 64 (idxOf c) z = 0 := by
          rcases hxab with rfl | rfl
          · rcases zero_choice b z (Or.inl hzops) with h0 | h0
            · exact ⟨false, h0⟩
            · exact ⟨true, h0⟩
          · rcases zero_choice a z (Or.inr hzops) with h0 | h0
            · exact ⟨false, h0⟩
            · exact ⟨true, h0⟩
        have hops128 : ∀ a b z : BitVec 128, z ∈ basicOps 128 a b → z ∈ ops 128 a b :=
          fun a b z hz => (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
        have hres := live_restrict (by decide : 0 < 64) (idxOf c) (idxOf_len c) (idxOf_lt c)
          hops128 rfl (goal7_cut_ne c) tail
        have hzc : 1 ≤ zCount (projS 64 (idxOf c)) (insert z rest) :=
          Finset.one_le_card.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hc⟩⟩
        have hk : k ≠ 0 := by
          rintro rfl
          change insert z rest = {goal7} at tail
          have hzg : z = goal7 := Finset.mem_singleton.mp (tail ▸ Finset.mem_insert_self z rest)
          exact goal7_cut_ne c (hzg ▸ hc)
        refine ⟨c, k - zCount (projS 64 (idxOf c)) (insert z rest), by omega, ?_⟩
        apply build_mono_av _ hres
        intro u hu
        simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, Finset.mem_insert] at hu ⊢
        obtain ⟨hne, v, rfl | hv, rfl⟩ := hu
        · exact absurd hc hne
        · exact ⟨hne, v, hrestS hv, rfl⟩
      · push_neg at hxab
        have hxr : x6w ∈ rest := by
          have hxS := hx
          rw [hs_eq] at hxS
          rcases Finset.mem_insert.mp hxS with e | hxS
          · exact absurd e.symm hxab.1
          rcases Finset.mem_insert.mp hxS with e | hxS
          · exact absurd e.symm hxab.2
          exact hxS
        have hiz : Indep z := indep_ops (hind a ha hxab.1) (hind b hb hxab.2) hzops
        have hind' : ∀ w ∈ insert z rest, w ≠ x6w → Indep w := by
          intro w hw hne
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hiz
          · exact hind w (hrestS hw) hne
        obtain ⟨c, j, hj, hbd⟩ := ih (insert z rest) (Finset.mem_insert_of_mem hxr) hind' tail
        exact ⟨c, j + 1, by omega, proj_step (by decide) (idxOf c) (idxOf_len c) (idxOf_lt c)
          ha hb hzops hrestS hbd⟩

def g0goal : BitVec 64 := 0xeaaaeaaaeaaaeaa8
def g0_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],
[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],
[0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15,16,17,18,19,24,25,26,27,20,21,22,23,28,29,30,31,32,33,34,35,40,41,42,43,36,37,38,39,44,45,46,47,48,49,50,51,56,57,58,59,52,53,54,55,60,61,62,63],
[0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15,32,33,34,35,40,41,42,43,36,37,38,39,44,45,46,47,16,17,18,19,24,25,26,27,20,21,22,23,28,29,30,31,48,49,50,51,56,57,58,59,52,53,54,55,60,61,62,63],
[0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15,16,17,20,21,18,19,22,23,24,25,28,29,26,27,30,31,32,33,36,37,34,35,38,39,40,41,44,45,42,43,46,47,48,49,52,53,50,51,54,55,56,57,60,61,58,59,62,63],
[0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15,32,33,36,37,34,35,38,39,40,41,44,45,42,43,46,47,16,17,20,21,18,19,22,23,24,25,28,29,26,27,30,31,48,49,52,53,50,51,54,55,56,57,60,61,58,59,62,63],
[0,1,4,5,8,9,12,13,2,3,6,7,10,11,14,15,16,17,20,21,24,25,28,29,18,19,22,23,26,27,30,31,32,33,36,37,40,41,44,45,34,35,38,39,42,43,46,47,48,49,52,53,56,57,60,61,50,51,54,55,58,59,62,63],
[0,1,4,5,8,9,12,13,2,3,6,7,10,11,14,15,32,33,36,37,40,41,44,45,34,35,38,39,42,43,46,47,16,17,20,21,24,25,28,29,18,19,22,23,26,27,30,31,48,49,52,53,56,57,60,61,50,51,54,55,58,59,62,63],
[0,1,8,9,2,3,10,11,4,5,12,13,6,7,14,15,16,17,24,25,18,19,26,27,20,21,28,29,22,23,30,31,32,33,40,41,34,35,42,43,36,37,44,45,38,39,46,47,48,49,56,57,50,51,58,59,52,53,60,61,54,55,62,63],
[0,1,8,9,2,3,10,11,4,5,12,13,6,7,14,15,32,33,40,41,34,35,42,43,36,37,44,45,38,39,46,47,16,17,24,25,18,19,26,27,20,21,28,29,22,23,30,31,48,49,56,57,50,51,58,59,52,53,60,61,54,55,62,63],
[0,1,8,9,4,5,12,13,2,3,10,11,6,7,14,15,16,17,24,25,20,21,28,29,18,19,26,27,22,23,30,31,32,33,40,41,36,37,44,45,34,35,42,43,38,39,46,47,48,49,56,57,52,53,60,61,50,51,58,59,54,55,62,63],
[0,1,8,9,4,5,12,13,2,3,10,11,6,7,14,15,32,33,40,41,36,37,44,45,34,35,42,43,38,39,46,47,16,17,24,25,20,21,28,29,18,19,26,27,22,23,30,31,48,49,56,57,52,53,60,61,50,51,58,59,54,55,62,63]]
def g0_pow : Array (List ℕ) := g0_idx.map (fun l => l.map (fun p => 2 ^ p))
def g0_inv : Array ℕ := Array.mk [0,1,2,3,4,5,8,9,6,7,10,11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_G_valid : (List.range 12).all (symValid 64 12 g0_idx g0_pow g0_inv g0goal) = true := by decide +kernel
def g0_L2 : Array (List (BitVec 64) × List (ℕ × ℕ)) := Array.mk [
([0xfff0fff0fff0ff0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc],[])
]
def g0_L3 : Array (List (BitVec 64) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaaaaaaaaaa,0xc8c8c8c8c8c8c8c8,0xff00ff00ff00ff00,0xfffffffffffff0f0],[]),
([0xaaaaaaaaaaaa8888,0xeeeeeeeeeeeeeeee,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaff00],[]),
([0x55aa55aa55aa55aa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffffffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0aff0aff0aff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffafffafffafff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafaf0f0fafaf0f0,0xffaaffaaff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f0f0f3f3f0f0,0xffaaffaaff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffafff0fffaaff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f5f0f0f0fff0f0,0xffaaffaaff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0fff0f0f0fff0f0,0xffaaffaaff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff0aff0fff00],[]),
([0xcc00cc00cc00ee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0],[]),
([0xfff0ff00fff0ff0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xff00ff00ff00ff00,0xfffffffffffffcfc],[(6,0)]),
([0xff00ff00ff00ff0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffffffffffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff3fff3fff3fff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff03ff03ff03ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff0fff0fff00],[]),
([0xaaaaaaaaaaaaaaaa,0xc0ccc0ccc0ccc0cc,0xff00ff00ff00ff00,0xfffffffffffff0f0],[]),
([0xcc00cc00cc00cc,0x3333333333333300,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0],[(4,0)]),
([0xff00cc00ff00cc,0x3333333333003300,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0],[(4,0)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaff88],[]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0cccc,0xff00ff00ff00ff00,0xfffffffffffff0f0],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff0fff0fff0c],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0fff0f0f0fff0f0,0xff33ff33ff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff3fff0fff33ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f0f0f3f3f0f0,0xff33ff33ff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0fff0f0,0xff0fff0fff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0fcf0f0f0fff0f0,0xff33ff33ff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaff0affaaff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff03ff0fff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafafafaf0f0,0xffaaffaaffaaff00],[]),
([0x444444444444cccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaff00],[]),
([0x555555555555aaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xff00ff00ffff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f3f3f3f0f0,0xff33ff33ff33ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0cccc,0xf0f0f0f0f0f0f0f0,0xff0fff0fff0fff00],[])
]
def g0_L4 : Array (List (BitVec 64) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff88ff88ff88ff88,0xffffffffffff0000],[]),
([0x44cc44cc44cc44cc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff8888],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff55ffffff0000],[]),
([0x55ff55ff55ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xaaaa8888aaaa8888,0xeeeeeeeeeeeeeeee,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xc8c8c8c8c8c8c8c8,0xff00ff00ff00ff00,0xffff0000ffff0000,0xfffffffff0f0f0f0],[(0,0)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaff00ffaaff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffffffffffffff00],[(6,1),(2,0),(8,0),(0,2)]),
([0xaaaaaaaaaaaaaaaa,0xc8c8c8c8c8c8c8c8,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(0,0)]),
([0xee00ee00ee00ee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffffffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffeeeeffff0000],[]),
([0xeeee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xeeeeeeeeeeee0000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,2)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0aff00ff0aff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff00aaffff0000],[]),
([0xaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0x55aa55aa55aa55aa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],[(0,3)]),
([0xaa00aa00aa00aa,0x5500550055005500,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffffffff0000],[(0,3)]),
([0xaa00aa00aa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,4),(2,4),(0,2)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff4444],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffafff00ffafff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaaffffff0000],[]),
([0x4444444444444444,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffffcccc],[]),
([0xaaaaaaaaaaaaaaaa,0xaaffaaffaaff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,5),(2,5)]),
([0xaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xaaaa0000aaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaff00ff00],[(4,6),(0,6),(0,2)]),
([0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaff00ffaaff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaff00ffaaff00,0xffffffffcccccccc],[]),
([0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0,0xff00ff00ff00ff00],[(6,7),(3,8)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaff00ffaaff00,0xffffffffffaaff00],[]),
([0x55000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaff00ff00],[(4,9),(0,9)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafaf0f0fafaf0f0,0xffaaff00ffaaff00,0xffffffff00000000],[]),
([0x44444444cccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffaaffaaff00ff00,0xffff0000ffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaff00ffaaff00,0xffffffffaaaa0000],[]),
([0x55550000ffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaff00ffaaff00,0xffffffffff00ff00],[]),
([0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaff00ff00],[(4,10),(0,10)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffeeeeffffcccc],[]),
([0x44444444cccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaaaaffff0000],[]),
([0xaaaaaaaaaaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,2),(2,2),(0,2)]),
([0xff00aa00ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,11),(2,11)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ffaaff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaaaaffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xaaff00ffaaaa0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,8),(2,8)]),
([0xaaaa0000aaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff0fff00ff00],[(9,7),(3,10),(0,8)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaff00ffaaff00,0xffffffffffff0000],[]),
([0xffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaff00ff00],[]),
([0x44444444cccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[]),
([0x55555555aaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xaaaaaaaaffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xaaaaaaaaaaaa0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaaaaffffaaaa],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ffaaffaa,0xffffff00ffffff00],[]),
([0xcc00cc00ee00ee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000],[]),
([0xcccceeee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xaaaaaaaa,0xaaaaaaaa0000aaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ffaaff00],[]),
([0xaaaa,0xaaaaaaaaaaaa0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xcccccccccccceeee,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(2,12),(0,12)]),
([0xaaaaaaaa,0xaaaaaaaaaaaa0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0x8888aaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff00ff0fff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffffc0c0],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff3fff00ff3fff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0fffffff0000],[]),
([0xff00ff00ff00ff0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffff0000ffff0000,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xfffffffffcfcfcfc],[(7,13),(0,14)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xff00ff00ff00ff00,0xffffffffffff0000],[(6,15),(0,14)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xff00ff00ff00ff00,0xffffccccffffcccc,0xfffffffff0f0f0f0],[(0,14)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcccccccccccccccc,0xff00ff00ff00ff00,0xfffffffffffff0f0],[(0,14)]),
([0xfff0fff0fff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,16)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xfffffffffffffcfc],[(0,14)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff03ff00ff03ff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff00ff0fff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000fffff0000],[]),
([0xf000f000f0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,17),(2,18),(0,18)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0cff0cff0cff0c,0xffffffffffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xc0ccc0ccc0ccc0cc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xfffffffff0f0f0f0],[(0,19)]),
([0xaaaaaaaaaaaaaaaa,0xc0ccc0ccc0ccc0cc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(0,19)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff00cc],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffccffffff0000],[]),
([0xcc00cc00cc00cc,0x3300330033003300,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffffffffffff0000],[(4,15)]),
([0xcc00cc00cc00cc,0x3333330033333300,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffffffff00000000],[(4,13)]),
([0xcc00cc00cc00cc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffffffffff00],[(8,19),(4,18),(0,20)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xccffccffccff0000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,18)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff00ffffff0000],[]),
([0xff00ffff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000],[]),
([0xff00ffffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaff88ffaaff88,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaaaaffff8888],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffffcccc],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff00ff0fff00,0xfffffffff0f0f0f0],[]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0cccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xfffffffff0f0f0f0],[]),
([0xff00cc00ff00cc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffffff00ff00],[(0,21)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff00ff0fff00,0xffffffffff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff00ff0fff00,0xffffffffcccccccc],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffccffffffcccc],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff0cff0fff0c,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff00ffffff00cc],[]),
([0xaaaaaaaaaaaa8888,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,2),(2,22),(0,22)]),
([0xff00ff00ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,18),(2,18)]),
([0xff00ff00ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffffffffff00],[(2,23),(8,23)]),
([0xff00ff00ff00cc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,18),(2,24),(10,20)]),
([0xff00ff00ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff0fff00,0xfffffffff0f0f0f0],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ffffff00,0xffffffffff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff0fff00,0xffffffff00000000],[]),
([0xcccccccc,0x3333333333330000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f3f0f0f0f0,0xff00ff00ff00ff00],[(11,25),(3,26)]),
([0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0fff0fff0f0f0f0,0xff00ff00ff00ff00],[(6,27),(2,18)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff00ff0fff00,0xffffffffff0fff00],[]),
([0xcc000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff33ff33ff00ff00],[(4,28),(0,29)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f0f0f3f3f0f0,0xff33ff00ff33ff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0cccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff0fff00ff00,0xffff0000ffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff00ff0fff00,0xffffffff0f0f0000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccc0000ffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff33ff33ff00ff00],[]),
([0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff0fff00ff00],[(4,25)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0cccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0f0fffff0000],[]),
([0xaaaa00aaaaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,30),(2,30),(0,2)]),
([0xff000f00ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,31),(2,18)]),
([0xfff00ff0f0f0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,26)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff00ff0fff00,0xffffffffffff0000],[]),
([0xffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff0fff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0cccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[]),
([0xffffffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaff00],[]),
([0xaaaaaaaaaaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaff00],[(4,32),(0,33),(0,32),(4,33)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xeeeeeeeeeeeecccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0x444444444444cccc,0xaaaaaaaaaaaa0000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,2),(2,33),(0,33)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaff00,0xffffffffffff0000],[]),
([0x444444444444cccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[]),
([0xaaaaaaaaaaaa0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffffaaaa],[(0,34)]),
([0xaaaa,0x5555555555550000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(0,34)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccc0000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffffcccc],[(8,35)]),
([0xcccc,0x3333333333330000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,35)]),
([0x888888888888aaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff0fff0fff00],[]),
([0xff00ff00ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0fff0fff0fff0f0,0xff00ff00ff00ff00],[(6,36),(2,37)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xccffccffccffcccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xff00ff00ff0000,0xaaaaaaaaaaaaaaaa,0xcc00cc00cc00cccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(8,18),(2,37),(2,23)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff0fff0fff00,0xffffffffffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0cccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(0,23)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaff00,0xffff0000ffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff0fff0fff00,0xffff0000ffff0000],[])
]
def g0_L5 : Array (List (BitVec 64) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff88ff88ff88ff88,0xffff0000ffff0000,0xffffffff00000000],[(0,0)]),
([0x44cc44cc44cc44cc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,1)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff88888888],[(0,2)]),
([0x55ff000055ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(1,3)]),
([0x8888888888888888,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(2,0),(8,1),(0,0),(10,1),(0,2),(8,4)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffffff00ff00],[(7,5),(2,6),(8,6),(1,7),(0,8)]),
([0xaaaaaaaaaaaaaaaa,0xc8c8c8c8c8c8c8c8,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(1,6),(0,6),(0,9)]),
([0xee00ee00ee00ee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],[(0,10)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xeeee0000eeee0000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(8,7),(1,11)]),
([0xeeeeeeee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,12)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xeeeeeeeeeeeeeeee,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(8,8),(4,9),(2,10),(6,9),(0,10),(0,13),(0,12)]),
([0xaa000000aa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(8,14),(2,14),(0,7),(1,15)]),
([0xaa00aa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,16)]),
([0xaa00aa00aa00aa,0x5500550055005500,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],[(0,17),(0,18)]),
([0xaa00aa00aa00aa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(0,19),(0,16),(0,18)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff44444444],[(0,20)]),
([0xaaaaaaaaaaaaaaaa,0xaaff0000aaff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(8,21),(2,21),(1,22)]),
([0x4444444444444444,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffcccccccc],[(0,23)]),
([0x4444444444444444,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(0,20),(8,24),(8,18),(0,23)]),
([0xaaaaaaaa,0xaaaaaaaa00000000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[]),
([0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,25)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaff00ffaaff00,0xffffffff00000000],[(1,26),(0,27),(0,28),(9,29),(4,28),(3,29),(0,30),(1,31)]),
([0xaaaa0000aaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaff00ffaaff00,0xffffffff00000000],[(4,32),(1,33),(0,32),(5,33),(0,34),(1,35)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xeeeecccceeeecccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(8,36),(9,37),(1,38)]),
([0x44444444cccccccc,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(9,7),(2,33),(0,33),(0,39)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaaaaffff0000],[(0,40),(0,25),(0,38),(8,41),(4,38),(2,41),(6,38),(0,41)]),
([0xaaaa0000aaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffaaaa0000],[(8,34),(1,39),(2,34),(5,39),(0,34),(7,39)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffaaaaffff0000],[]),
([0xaaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(8,42),(2,42),(0,42),(1,43)]),
([0x55550000ffff0000,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(0,43),(8,35),(2,35),(0,35)]),
([0xaaaa0000aaaa0000,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(0,40),(9,26),(3,26),(1,26),(8,26),(2,26),(0,26)]),
([0xaaaaaaaa,0xaaaa0000aaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(0,25),(8,27),(2,27),(0,27)]),
([0xaaaa0000aaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffcccccccc],[(8,36),(2,28),(0,28),(1,38)]),
([0xff000000ff0000,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(1,44),(9,45),(3,45),(4,29),(0,29),(0,37)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaff00ffaaff00,0xffff0000ffff0000,0xffffffff00000000],[(0,46),(1,47)]),
([0x44444444cccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,48)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffaaaa0000],[(0,49)]),
([0x55550000ffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(0,49)]),
([0xaaaa0000aaaa0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaaaaffffaaaa,0xffffffff00000000],[(1,50)]),
([0xaaaa0000aaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(8,46),(1,48),(2,46),(5,48),(0,46),(7,48)]),
([0xffff0000,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(0,51),(8,47),(2,47),(0,47)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaaaaffffaaaa,0xffffffffffff0000],[(0,52),(0,43),(0,25)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000aaaa0000,0xffffffff00000000],[(1,43)]),
([0xffffaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,25)]),
([0xaaaa0000aaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(8,7),(2,7),(0,7),(1,43)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xcccccccceeeeeeee,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(8,53),(2,54),(0,54),(1,55)]),
([0xaaaa0000,0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(0,25),(0,56),(8,57),(2,57),(0,57)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffff0000ffffaaaa],[(0,25)]),
([0xaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(0,58),(0,40),(0,59),(8,16),(4,59),(2,16),(6,59),(0,16)]),
([0xaaaa,0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(0,60)]),
([0xaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[]),
([0xaaaaaaaa,0xaaaa0000aaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(0,25)]),
([0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffccccffffcccc],[(8,53),(8,16)]),
([0xaaaaaaaa,0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(6,61),(8,62),(2,62)]),
([0xaaaaaaaa,0x5555555500000000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,50)]),
([0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(0,25),(0,60)]),
([0xaaaaaaaa,0xffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(0,25),(0,56)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff55550000],[(0,49)]),
([0xaaaa0000ffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(0,49)]),
([0x5555000055550000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(1,51)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffc0c0c0c0],[(0,63)]),
([0xfff00000fff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(8,64),(1,65)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(6,66),(1,67),(0,67),(0,68)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xfffffffff0f0f0f0],[(0,69),(0,67),(0,70)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(0,63),(6,71),(0,68),(4,70),(0,70)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xfffffffffcfcfcfc],[(0,67),(0,72)]),
([0xf0000000f0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(8,73),(2,74),(0,74),(1,75)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xff00ff00ff00ff00,0xffffffffffff0000],[(0,68),(0,72),(6,76)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0cff0cff0cff0c,0xffff0000ffff0000,0xffffffff00000000],[(0,77)]),
([0xaaaaaaaaaaaaaaaa,0xc0ccc0ccc0ccc0cc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(1,78),(0,78),(0,79)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00cc00cc],[(0,80)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xccff0000ccff0000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(8,74),(1,81)]),
([0xcc00cc00cc00cc,0x3300330033003300,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],[(4,66),(0,82)]),
([0xcc00cc00cc00cc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffffff00ff00],[(8,78),(5,74),(1,83),(0,84)]),
([0xcc00cc00cc00cc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(2,77),(8,79),(0,80),(10,85),(0,82),(0,84)]),
([0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(8,74),(2,74),(1,86)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffcccc0000],[(0,49)]),
([0xff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(0,49)]),
([0xaaaaaaaaaaaaaaaa,0xcccc0000cccc0000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffccccffffcccc,0xffffffff00000000],[(9,87)]),
([0xaaaaaaaaaaaaaaaa,0xcccc0000cccc0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(9,88)]),
([0xaaaa8888aaaa8888,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(8,7),(2,89),(0,89),(1,90)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffccccffffcccc,0xffffffffcccccccc],[(0,91)]),
([0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffff00ff00],[(8,92),(2,92),(6,91)]),
([0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(3,93),(9,93)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffccccffffcccc,0xfffffffff0f0f0f0],[(0,69),(9,94),(2,94),(0,72)]),
([0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffcccccccc],[(8,95),(2,96),(1,97)]),
([0xff00cc00ff00cc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(8,74),(2,98),(1,99),(10,83),(0,94)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffffcccc],[(8,8),(0,23),(0,100),(8,16),(4,70),(8,84),(6,70),(10,84),(8,101),(8,102),(0,72),(2,103),(2,72),(0,103)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffffffcccc],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffccccffffcccc,0xffffffffffffcccc],[(8,104)]),
([0xff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffff00ff00],[(8,105),(2,105),(0,106),(6,91)]),
([0xffffcccc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(0,91)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffccccffffcccc,0xffffffffffff0000],[(8,104),(0,91)]),
([0xffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffcccccccc],[(8,106),(0,91)]),
([0xff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(8,107),(2,107),(1,86)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff0000cccc],[(0,91)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000ff0000,0xffffffff00000000],[(1,86)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffcccccccc],[(0,91)]),
([0xcccccccc,0x3333333300000000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(8,87)]),
([0xcccccccc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(0,91),(9,86),(0,108)]),
([0x88888888aaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(1,61)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff00ff0fff00,0xffffffff00000000],[(1,45),(0,62),(0,96),(9,109),(0,92),(3,110),(0,111),(5,112)]),
([0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0fff0f0f0fff0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(6,113),(3,114),(2,115),(7,116)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xccffccccccffcccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(8,95),(9,117),(1,97)]),
([0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcc00cccccc00cccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(8,74),(3,114),(3,93),(3,118)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff00ffffff0000],[(0,119),(7,61),(0,97),(8,120),(4,97),(2,120),(6,91),(0,101)]),
([0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00ff0000],[(8,115),(3,118),(2,115),(9,118)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffff00ffffff0000],[]),
([0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xff00ffff00000000],[(11,116),(7,116),(1,86)]),
([0xff000000ff0000,0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(1,121),(7,109),(3,117),(4,109),(0,117)]),
([0xff000000ff0000,0xff00ff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(0,101),(5,110),(1,110),(4,110),(0,110)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff00ff0fff00,0xffff0000ffff0000,0xffffffff00000000],[(0,122),(1,123)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0cccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,93),(0,124)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00ff0000],[(0,49)]),
([0xaaaaaaaaaaaaaaaa,0xcccc0000ffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(0,49)]),
([0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(8,122),(3,124),(2,122),(9,124)]),
([0xffff0000,0xff00ff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(0,88),(8,123),(2,123)]),
([0xffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(0,49)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000,0xffffffffffff0000],[(0,125)]),
([0xaaaaaaaaaaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(0,58),(0,25),(8,126),(8,127),(0,128),(8,19),(0,129),(2,126),(2,127),(4,128),(2,19),(4,129),(0,126),(0,127),(6,128),(0,19),(6,129)]),
([0xaaaaaaaaaaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(8,130),(0,131),(2,130),(4,131),(0,130),(6,131),(0,132),(0,58)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000,0xffffffffffffaaaa],[(0,132),(0,25)]),
([0xaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(0,58),(0,133)]),
([0x5555555555550000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(0,40),(0,133)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccc0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(8,101),(0,134)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000,0xffffffffffffcccc],[(0,134),(8,102)]),
([0xcccc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(0,91),(0,135)]),
([0xff00ff00ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(0,19),(6,136),(8,137),(4,138),(0,139),(4,76),(0,140),(2,137),(0,138),(4,139),(0,76),(4,140),(0,102),(6,91)]),
([0xff00ff00ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(8,141),(2,142),(2,141),(8,142),(0,102),(6,135)]),
([0xaaaaaaaaaaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(8,143),(2,143),(0,143),(0,43),(0,52),(1,60)]),
([0xff00ff00ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(8,144),(2,144),(0,86),(0,104),(7,108)]),
([0xffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[]),
([0xaaaa0000aaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,25),(1,56)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xccccccccffffcccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(8,106),(0,91)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(0,40),(0,25),(0,91),(8,101),(4,91),(2,101),(6,91),(0,101)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffffff0000],[]),
([0xffff0000,0xffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(0,125)])
]
def g0_L6 : Array (List (BitVec 64) × List (ℕ × ℕ)) := Array.mk [
([0x8888888888888888,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(2,0),(8,1),(0,0),(10,1),(1,2),(8,3),(0,2),(9,3),(0,4)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xeeeeeeeeeeeeeeee,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(9,5),(8,5),(4,6),(2,7),(6,6),(0,7),(0,8),(1,9),(1,8),(0,9),(0,10)]),
([0xaa00aa00aa00aa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,11),(1,12),(1,11),(0,12),(0,13),(0,14)]),
([0x4444444444444444,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(1,15),(8,16),(0,15),(9,16),(8,13),(1,17),(0,17),(0,18)]),
([0xaaaa0000aaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(1,19),(1,20),(8,21),(8,22),(0,23),(8,11),(1,24),(2,21),(2,22),(4,23),(2,11),(5,24),(0,21),(0,22),(6,23),(0,11),(7,24),(1,25),(0,26),(1,27),(0,28),(1,29),(0,30),(0,31),(0,32),(9,33),(4,32),(3,33),(6,32),(1,33)]),
([0xaaaa0000aaaa0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(8,34),(1,35),(2,34),(5,35),(0,34),(7,35),(0,36),(1,37),(0,38),(1,19),(0,39),(1,40)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffaaaaffffaaaa,0xffffffff00000000],[(0,38),(1,20),(0,41),(1,42),(0,43)]),
([0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,19),(1,44),(0,45),(8,12),(4,45),(2,12),(6,45),(0,12),(0,46),(0,47),(0,48),(0,49),(0,50),(0,31),(0,51),(0,52),(8,53),(4,52),(2,53),(6,52),(0,53)]),
([0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,28),(1,50),(0,19),(0,54),(0,55),(0,56)]),
([0x5555000055550000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,44),(0,57),(1,58),(1,54),(0,59)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(1,60),(6,61),(0,60),(7,61),(0,62),(5,63),(4,63),(1,63),(0,63),(0,64)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,62),(1,65),(6,66),(0,65),(7,66),(0,67)]),
([0xcc00cc00cc00cc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(2,68),(8,69),(1,70),(10,71),(0,70),(11,71),(0,72),(1,73),(0,73),(0,74)]),
([0xaaaaaaaaaaaaaaaa,0xcccc0000cccc0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(8,75),(0,76),(9,77),(0,78),(0,79)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffcccccccc],[(8,5),(0,17),(0,32),(1,52),(1,80),(8,12),(4,63),(8,73),(6,63),(10,73),(0,81),(8,82),(9,75),(9,83),(1,84),(2,85),(0,65),(3,86),(3,84),(0,85),(2,65),(1,86),(0,87),(0,88),(1,89),(8,90),(1,91)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffccccffffcccc,0xffffffff00000000],[(0,78),(8,83),(0,92),(1,93),(0,88),(9,94)]),
([0xcccccccc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(1,95),(8,96),(0,97),(0,98),(0,99)]),
([0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(0,11),(7,100),(8,101),(4,102),(0,103),(4,66),(0,104),(2,101),(0,102),(4,103),(0,66),(4,104),(0,83),(7,97),(1,105),(0,106),(1,107),(0,94),(0,108),(0,33),(0,53),(0,85),(4,109),(4,85),(0,109),(0,82),(0,110)]),
([0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(8,111),(3,112),(2,111),(9,112),(0,113),(7,114),(0,83),(7,98),(0,115),(1,116)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000,0xffff0000ffff0000,0xffffffff00000000],[(0,117),(1,117),(0,118)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(0,4),(0,10),(8,14),(0,18),(4,4),(4,10),(2,14),(4,18),(6,4),(6,10),(0,14),(6,18),(0,119),(0,120),(0,121),(0,48),(0,122),(0,123),(0,64),(0,67),(2,74),(8,74),(2,64),(2,67),(0,74),(10,74),(0,124),(0,87),(0,125),(0,126),(8,127),(8,128),(8,64),(8,67),(4,74),(6,74),(4,124),(4,87),(4,125),(4,126),(2,127),(2,128),(6,124),(6,87),(6,125),(6,126),(0,127),(0,128)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffffff0000],[(0,39),(0,41),(1,55),(0,59),(0,129),(0,50),(0,79),(0,92),(1,99),(8,115),(0,88),(8,130),(4,79),(4,92),(5,99),(2,115),(4,88),(2,130),(6,79),(6,92),(7,99),(0,115),(6,88),(0,130),(1,117),(1,131)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0xffffffffffff0000],[(0,118),(0,131),(1,131)]),
([0xffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(0,28),(1,132),(0,133),(8,94),(4,133),(2,94),(6,133),(0,94),(0,134),(0,131),(1,135),(0,40),(0,56),(0,93),(8,116),(4,93),(2,116),(6,93),(0,116)]),
([0xffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,135),(0,131),(0,136)])
]
def g0_L7 : Array (List (BitVec 64) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,0),(0,1),(8,2),(0,3),(4,0),(4,1),(2,2),(4,3),(6,0),(6,1),(0,2),(6,3),(0,4),(0,5),(0,6),(1,7),(1,8),(0,9),(1,4),(1,5),(1,6),(0,7),(0,8),(1,9),(0,10),(0,11),(2,12),(8,12),(2,10),(2,11),(0,12),(10,12),(0,13),(1,14),(0,15),(1,16),(8,17),(8,18),(1,13),(0,14),(1,15),(0,16),(9,17),(9,18),(8,10),(8,11),(4,12),(6,12),(4,13),(5,14),(4,15),(5,16),(2,17),(2,18),(5,13),(4,14),(5,15),(4,16),(3,17),(3,18),(6,13),(7,14),(6,15),(7,16),(0,17),(0,18),(7,13),(6,14),(7,15),(6,16),(1,17),(1,18),(0,19),(0,20),(0,21),(1,21),(0,22),(0,23),(0,24),(1,23),(1,24)])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_2_0 : checkBlockP 64 jumps6 g0goal 12 g0_pow 2 g0_L2 (Array.mk []) 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_2 : ∀ i < g0_L2.size, checkNodeP 64 jumps6 g0goal 12 g0_pow 2 g0_L2 (Array.mk []) i = true := by
  intro i hi
  have hsz : g0_L2.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g0_chk_2_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_3_0 : checkBlockP 64 jumps6 g0goal 12 g0_pow 3 g0_L3 g0_L2 0 38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_3 : ∀ i < g0_L3.size, checkNodeP 64 jumps6 g0goal 12 g0_pow 3 g0_L3 g0_L2 i = true := by
  intro i hi
  have hsz : g0_L3.size = 38 := by decide +kernel
  have hi' : i < 38 := hsz ▸ hi
  exact checkBlockP_at g0_chk_3_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_4_0 : checkBlockP 64 jumps6 g0goal 12 g0_pow 4 g0_L4 g0_L3 0 60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_4_1 : checkBlockP 64 jumps6 g0goal 12 g0_pow 4 g0_L4 g0_L3 60 60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_4_2 : checkBlockP 64 jumps6 g0goal 12 g0_pow 4 g0_L4 g0_L3 120 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_4 : ∀ i < g0_L4.size, checkNodeP 64 jumps6 g0goal 12 g0_pow 4 g0_L4 g0_L3 i = true := by
  intro i hi
  have hsz : g0_L4.size = 145 := by decide +kernel
  have hi' : i < 145 := hsz ▸ hi
  by_cases h0 : i < 60
  · exact checkBlockP_at g0_chk_4_0 i (by omega) (by omega)
  ·
    by_cases h1 : i < 120
    · exact checkBlockP_at g0_chk_4_1 i (by omega) (by omega)
    ·
      exact checkBlockP_at g0_chk_4_2 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_5_0 : checkBlockP 64 jumps6 g0goal 12 g0_pow 5 g0_L5 g0_L4 0 60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_5_1 : checkBlockP 64 jumps6 g0goal 12 g0_pow 5 g0_L5 g0_L4 60 60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_5_2 : checkBlockP 64 jumps6 g0goal 12 g0_pow 5 g0_L5 g0_L4 120 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_5 : ∀ i < g0_L5.size, checkNodeP 64 jumps6 g0goal 12 g0_pow 5 g0_L5 g0_L4 i = true := by
  intro i hi
  have hsz : g0_L5.size = 137 := by decide +kernel
  have hi' : i < 137 := hsz ▸ hi
  by_cases h0 : i < 60
  · exact checkBlockP_at g0_chk_5_0 i (by omega) (by omega)
  ·
    by_cases h1 : i < 120
    · exact checkBlockP_at g0_chk_5_1 i (by omega) (by omega)
    ·
      exact checkBlockP_at g0_chk_5_2 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_6_0 : checkBlockP 64 jumps6 g0goal 12 g0_pow 6 g0_L6 g0_L5 0 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_6 : ∀ i < g0_L6.size, checkNodeP 64 jumps6 g0goal 12 g0_pow 6 g0_L6 g0_L5 i = true := by
  intro i hi
  have hsz : g0_L6.size = 25 := by decide +kernel
  have hi' : i < 25 := hsz ▸ hi
  exact checkBlockP_at g0_chk_6_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_7_0 : checkBlockP 64 jumps6 g0goal 12 g0_pow 7 g0_L7 g0_L6 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_7 : ∀ i < g0_L7.size, checkNodeP 64 jumps6 g0goal 12 g0_pow 7 g0_L7 g0_L6 i = true := by
  intro i hi
  have hsz : g0_L7.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g0_chk_7_0 i (by omega) (by omega)
theorem g0_L2_sound : ∀ i < g0_L2.size, ¬ live (basicOps 64) g0goal 2 (g0_L2[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_G_valid (fun j hj => by simp at hj) g0_chk_2
theorem g0_L3_sound : ∀ i < g0_L3.size, ¬ live (basicOps 64) g0goal 3 (g0_L3[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_G_valid g0_L2_sound g0_chk_3
theorem g0_L4_sound : ∀ i < g0_L4.size, ¬ live (basicOps 64) g0goal 4 (g0_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_G_valid g0_L3_sound g0_chk_4
theorem g0_L5_sound : ∀ i < g0_L5.size, ¬ live (basicOps 64) g0goal 5 (g0_L5[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_G_valid g0_L4_sound g0_chk_5
theorem g0_L6_sound : ∀ i < g0_L6.size, ¬ live (basicOps 64) g0goal 6 (g0_L6[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_G_valid g0_L5_sound g0_chk_6
theorem g0_L7_sound : ∀ i < g0_L7.size, ¬ live (basicOps 64) g0goal 7 (g0_L7[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_G_valid g0_L6_sound g0_chk_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_sublists : rows6.sublists.filter (fun ws => cover 64 jumps6 g0goal ws) = [rows6] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g0_top_match : sameSet (rows6.map (actB 64 (g0_pow[0]?.getD []))) (g0_L7[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g0_no_build : ¬ build (basicOps 64) g0goal 7 rows6.toFinset :=
  no_build_of_top g0_G_valid (by decide) g0_sublists g0_top_match (g0_L7_sound 0 (by decide))
def g1goal : BitVec 64 := 0xeaeaeaaaeaeaeaa8
def g1_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],
[0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,8,9,10,11,12,13,14,15,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,48,49,50,51,52,53,54,55,40,41,42,43,44,45,46,47,56,57,58,59,60,61,62,63],
[0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15,16,17,20,21,18,19,22,23,24,25,28,29,26,27,30,31,32,33,36,37,34,35,38,39,40,41,44,45,42,43,46,47,48,49,52,53,50,51,54,55,56,57,60,61,58,59,62,63],
[0,1,4,5,2,3,6,7,16,17,20,21,18,19,22,23,8,9,12,13,10,11,14,15,24,25,28,29,26,27,30,31,32,33,36,37,34,35,38,39,48,49,52,53,50,51,54,55,40,41,44,45,42,43,46,47,56,57,60,61,58,59,62,63]]
def g1_pow : Array (List ℕ) := g1_idx.map (fun l => l.map (fun p => 2 ^ p))
def g1_inv : Array ℕ := Array.mk [0,1,2,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_G_valid : (List.range 4).all (symValid 64 4 g1_idx g1_pow g1_inv g1goal) = true := by decide +kernel
def g1_L2 : Array (List (BitVec 64) × List (ℕ × ℕ)) := Array.mk [
([0xf0f0fff0f0f0ff0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc],[])
]
def g1_L3 : Array (List (BitVec 64) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaaaaaaaaaa,0xc8c8c8c8c8c8c8c8,0xffffff00ffffff00,0xfffffffff0f0f0f0],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaa88888888,0xeeeeeeeeeeeeeeee,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafa00fafafa00,0xfffffffff0f0f0f0],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf2f2f2f2f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff0affffff00],[]),
([0x5a5a5a5a5a5a5a5a,0xcccccccccccccccc,0xffffff00ffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfbfbfbfbf0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffafffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffaaffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0fafaf0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xeeeeeeeecccccccc,0xfafafafaf0f0f0f0,0xffffff00ffffff00],[]),
([0x44444444cccccccc,0xaaaaaaaaaaaaaaaa,0xfafafafaf0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0,0xffffffaaffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0,0xff55ff00ffffff00],[]),
([0x55555500ffffff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0],[]),
([0x44444444cccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffffffaaffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0faf0f0f0f0,0xffffff00ffffff00],[]),
([0x55555555aaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xc0c0c0c0e0e0e0e,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffffff00ffffff00],[]),
([0xcc000000ee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0],[]),
([0xf0f0f000f0f0f0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff3fffffff00],[]),
([0x3f3f3f3f3c3c3c3c,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xffffff00ffffff00,0xfffffffffcfcfcfc],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f3f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff03ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f300f3f3f300,0xfffffffff0f0f0f0],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f3f3f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff0fffffff00],[]),
([0xf0f0f0ff0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf8f8f8f8,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffaaffffff88],[]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0cccccccc,0xffffff00ffffff00,0xfffffffff0f0f0f0],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccc00ffffff00,0xf0f0f0f0f0f0f0f0,0xffffffffcccccccc],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff0fffffff0c],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccc00cccccc00,0xf0f0f0f0f0f0f0f0,0xffffffffffffffcc],[(2,0)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0ccc0c0c0cc,0xffffff00ffffff00,0xfffffffff0f0f0f0],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0fff0f0f0f0,0xffffff00ffffff00],[]),
([0xff000000cc,0x3333330033333300,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0],[(2,0)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0fff0f0f0fc,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f3f0f0f0f0,0xffffff33ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f3f0f0f0f0,0xffccff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccc00ffffff00,0xcccccccccccccccc,0xf3f3f3f3f0f0f0f0],[]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0cccccccc,0xf0f0f0f0f0f0f0f0,0xffffff0fffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f3f0f0f0f0,0xffffff00ffffff00],[]),
([0x555555aa555555aa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccc88cccccc88,0xf0f0f0f0f0f0f0f0,0xffffffffffffff00],[]),
([0xaaaaaaaaaaaaaa00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffaaffffffaa],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafff0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3fff0f0f0f0,0xffffff00ffffff00],[]),
([0xf0f0ff00f0f0ff0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccc0ccccccc0c,0xf0f0f0f0f0f0f0f0,0xffffffffffffff00],[]),
([0xcc000000cc,0x3333333333333300,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0],[(2,0)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafafafafaf0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f3f3f3f3f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccc00cccccccc,0xf0f0f0f0f0f0f0f0,0xffffffffffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xccccccffcccccccc,0xf0f0f0fff0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccc00cccccccc,0xf0f0f0fff0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafafaf0faf0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f3f3f0f3f0,0xffffff00ffffff00],[])
]
def g1_L4 : Array (List (BitVec 64) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf8f8f8f8f8f8f8f8,0xffffff00ffffff00,0xffffffff00000000],[]),
([0x4c4c4c4c4c4c4c4c,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff88ffffff88,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff5fff00ff5fff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff88888888],[]),
([0x5f5f5f5f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0x5f5f5f005f5f5f00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffff00000000],[]),
([0xaaaaaaaa88888888,0xeeeeeeeeeeeeeeee,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xc8c8c8c8c8c8c8c8,0xff00ff00ff00ff00,0xffff0000ffff0000,0xfffffffff0f0f0f0],[(0,0)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,1)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafafafafafa,0xffffff00ffffff00,0xfffffffff0f0f0f0],[(2,2),(0,0),(0,3),(0,1)]),
([0xaaaaaaaaaaaaaaaa,0xc8c8c8c8c8c8c8c8,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,0)]),
([0xe0e0e0e0e0e0e0e,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffffff00ffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffeeff00ffeeff00,0xffffffff00000000],[]),
([0xee000000ee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xeeeeeeee00000000,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,1)]),
([0xeeeeeeee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xeeeeee00eeeeee00,0xf0f0f0f0f0f0f0f0,0xffffffff00000000],[(2,3)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf2f2f2f2f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,4)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0a0affff0000],[(0,5)]),
([0xa0a0a0a00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,4),(0,1),(0,5)]),
([0xa0a0a0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0x5a5a5a5a5a5a5a5a,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,6)]),
([0xa0a0a0a0a0a0a0a,0x5050505050505050,0xcccccccccccccccc,0xffffff00ffffff00,0xffffffff00000000],[(0,6)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff44444444],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfbfbfbfbf0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,7)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffafafffff0000],[(0,8)]),
([0xaaaaaaaaaaaaaaaa,0xafafafaf00000000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,7),(0,8)]),
([0x4444444444444444,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffcccccccc],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfaf0faf0faf0faf0,0xffffff00ffffff00,0xffffffff00000000],[]),
([0x4444cccc4444cccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffaa00aa00],[]),
([0x5555ffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0x5555aaaa5555aaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffffff00ffffff00],[(0,9)]),
([0xffaaffaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaa00aa00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaaaaffff0000],[(0,9)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffaaffff0000],[(0,9)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0fafaf0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,10)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff00aaffff0000],[(0,9)]),
([0xaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,10),(0,10),(0,9)]),
([0xaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff55ff00ff55ff00,0xffffffffffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff55005500],[]),
([0xaaaaaaaaaaaaaaaa,0xaaaaffff00000000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaa,0xaaaaaaaa00000000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0,0xff00ff00ff00ff00,0xffffff00ffffff00],[]),
([0xff000000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0,0xffff0000ffff0000],[(0,1)]),
([0xaaaaaaaaaaaaaaaa,0xeeeeeeeecccccccc,0xfafafafaf0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,11)]),
([0x44444444cccccccc,0xaaaaaaaaaaaaaaaa,0xfafafafaf0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,12)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0,0xff00ff00ff00ff00,0xffffaaaaffff0000],[(0,13)]),
([0x55005500ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0,0xffff0000ffff0000],[(1,14)]),
([0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0,0xffffff00ffffff00],[(0,11),(0,12),(0,13),(0,15)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xeeeeeeeecccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0x44444444cccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaaaaffff0000],[(0,16)]),
([0x44444444cccccccc,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,1),(0,12),(0,16)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffaaffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffaaffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaff00ff00,0xffffffaaffffff00],[]),
([0x55000000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffaaaaffff0000],[(0,9)]),
([0xffaa0000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000],[(0,9)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaff00ff00,0xffffaaaaffff0000],[(0,9)]),
([0x55005500ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffaaaaffff0000],[(0,9)]),
([0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffaaffffff00],[(2,13),(0,16),(0,13),(2,16)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaff00ff00,0xffffff00ffffff00],[(0,9)]),
([0xff000000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffaaaaffff0000],[(0,9)]),
([0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff55ff00ffffff00],[(2,14),(0,14),(0,9)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffaaffffff00],[]),
([0xaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,17),(0,17),(0,9)]),
([0x55555500ffffff00,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0],[(0,9),(2,15),(0,15)]),
([0xaaaaaaaaaaaaaaaa,0xaaaaffaa0000ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000],[(0,9)]),
([0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,1),(0,1),(0,9)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[]),
([0x44444444cccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffaaffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff55ff00ffffff00,0xffffffff00000000],[]),
([0x55555555aaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,18)]),
([0xaaaaaaaa00000000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffaaaaaaaa],[(0,18)]),
([0x55555500ffffff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffff00000000],[]),
([0xc0c0c0c0e0e0e0e,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,19)]),
([0xcccc0000eeee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[(0,20)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xcccccccceeeeeeee,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(0,19),(0,20)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ffaaffaa,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffff00ffffffaa],[(2,21),(0,21)]),
([0xaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaa,0x5555555500000000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(0,18)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffc0c0c0c0],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff3f3fffff0000],[(0,22)]),
([0x3f3f3f3f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(0,22)]),
([0x3c3c3c3c3c3c3c3c,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xfffffffffcfcfcfc],[(0,23),(0,24)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xffffff00ffffff00,0xffffffff00000000],[(0,24)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcccccccccccccccc,0xffffff00ffffff00,0xfffffffff0f0f0f0],[(0,24)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xfffffffffcfcfcfc],[(0,24)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f3f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,25)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0303ffff0000],[(0,26)]),
([0x303030300000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,25),(0,25),(0,26)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff0cffffff0c,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffcfff00ffcfff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff0c0c0c0c],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xcfcfcfcf00000000,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,25)]),
([0xc0c0c0c0c0c0c0c,0x3333333330303030,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,23)]),
([0xc0c0c0c0c0c0c0c,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffffff00ffffff00,0xfffffffff0f0f0f0],[(0,27),(0,25)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xcfcfcf00cfcfcf00,0xf0f0f0f0f0f0f0f0,0xffffffff00000000],[(2,27)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffccff00ffccff00,0xffffffffffff0000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffcc00cc00],[]),
([0xf0fffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xf0ff0f00f0ff0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffffccffcc],[]),
([0xf0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,28),(0,29)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f3f3f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,28)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000fffff0000],[(0,29)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0f0fffff0000],[(0,29)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff0000cccc],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff0f00000000,0xffffff00ffffff00],[(0,29)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffff0fffff0000],[(0,29)]),
([0xcccc0000cccc,0x3333333333330000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f0f3f0f3f0f3f0,0xffffff00ffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xc0c0ccccc0c0cccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff0f000f00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xccccffff00000000,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,25),(0,29)]),
([0xf0f0f0ff0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,30)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccc00000000,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffcccccccc],[(2,30)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf8f8f8f8,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,31)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaaaaffff8888],[(0,32)]),
([0xaaaaaaaa88888888,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,1),(0,31),(0,32)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0cccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xfffffffff0f0f0f0],[(0,33)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffffff00ffffff00,0xfffffffff0f0f0f0],[(0,33),(2,34)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0f0fffff0c0c],[(0,35)]),
([0xf0f0f0f0c0c0c0c,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,25),(0,35)]),
([0xaaaaaaaaaaaaaaaa,0xcccccc00cccccc00,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffcccccccc],[(0,36)]),
([0xf0f0f000f0f0f00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffffff00ffffff00,0xfffffffff0f0f0f0],[(0,37),(0,38),(2,39)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffffffffcc],[(0,36)]),
([0xff000000cc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,38),(0,40),(0,39)]),
([0xffff0000cccc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffcccccccc],[]),
([0xcccccccc,0x3333333300000000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,30)]),
([0x88888888aaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f3f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f3f0f0f0f0,0xff00ff00ff00ff00,0xffffff00ffffff00],[]),
([0xff000000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f3f0f0f0f0,0xffff0000ffff0000],[(0,25)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f3f0f0f0f0,0xff00ff00ff00ff00,0xffff3333ffff0000],[(0,41)]),
([0xaaaaaaaaaaaaaaaa,0xcc00cc00ff00ff00,0xcccccccccccccccc,0xf3f3f3f3f0f0f0f0,0xffff0000ffff0000],[(1,42)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcfcfcfcfcccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,41),(2,43)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xcfcfcfcfcccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0cccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0f0fffff0000],[(0,44)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xc0c0c0c0cccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,25),(0,33),(0,44)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff0fffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffff0fffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff0fff00ff00,0xffffff0fffffff00],[]),
([0xcc000000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff3333ffff0000],[(2,29)]),
([0xff0f0000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000],[(0,29)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff0fff00ff00,0xffff0f0fffff0000],[(0,29)]),
([0xaaaaaaaaaaaaaaaa,0xcc00cc00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff3333ffff0000],[(2,29)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff0fffffff00],[(2,41),(0,44)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff0fff0fff00ff00,0xffffff00ffffff00],[(0,29)]),
([0xff000000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0f0fffff0000],[(0,29)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfff0ff00ffffff00],[(2,42),(0,29)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffff0fffffff00],[]),
([0xf00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,45),(0,38),(0,29)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f000ffffff00,0xf0f0f0f0f0f0f0f0],[(2,43),(0,29),(2,34)]),
([0xf0fff0f0000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000],[(0,29)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f3f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0cccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,33)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff0fffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffccff00ffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccc00ffffff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffff00000000],[(0,34)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffff000000],[]),
([0xffffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xffff0000ffff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafaf0fafafaf0,0xffffff00ffffff00,0xffffffff00000000],[]),
([0x444444cc444444cc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffaaaaaa00],[]),
([0x555555ff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaa00aaaaaa00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffaaffffffaa,0xffffffff00000000],[(0,46)]),
([0xaaaaaaaaaaaaaaaa,0xcccccc88cccccc88,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,47)]),
([0xf0f0f0a0f0f0f0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffffff00ffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffaaffffffaa,0xffffffffffffff00],[(0,48),(0,47),(2,47),(0,9)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffaa00000000],[(0,9)]),
([0xffffffaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaa000000aa,0x5555550055555500,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffff00000000],[(0,46)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff55555500],[]),
([0xaaaaaaaaaaaaaaaa,0xaaaaaaff00000000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,49),(0,49)]),
([0x5555550055555500,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffffffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffcccccc00],[]),
([0xf0f0fff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,50)]),
([0xaaaaaaaaaaaaaaaa,0xcccccc00cccccc00,0xf0f0f0f0f0f0f0f0,0xffffffccffffffcc,0xffffffff00000000],[(2,51),(0,36)]),
([0xaaaaaaaaaaaaaaaa,0xcccccc00cccccc00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffffffffff00],[(0,36)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0fcf0f0f0fc,0xffffff00ffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccc0ccccccc0c,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,52)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff000000cc],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffff0f00000000],[(0,29)]),
([0xcc000000cc,0x3333330033333300,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffffffff00000000],[(2,51)]),
([0xcc000000cc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffffffffff00],[(2,52),(2,29),(0,53)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f0f3f3f3f0,0xffffff00ffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0ccc0c0c0cc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,37)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff0f0f0f00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xccccccff00000000,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,38)]),
([0xff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,38),(0,38)]),
([0xaaaaaaaaaaaaaa00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,54),(0,54),(0,9),(0,48)]),
([0xf0f0f0f0f0f0f00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,55),(0,29),(2,53)]),
([0xff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffffffffff00],[(0,56),(2,56)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffffffff00],[]),
([0xffffff00,0xff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0],[]),
([0xaaaaaa00aaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0fff0f0f0f0,0xffffff00ffffff00],[]),
([0xff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0fff0f0f0f0,0xffffff00ffffff00],[(0,57),(0,58)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xccccccffcccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xff00000000,0xaaaaaaaaaaaaaaaa,0xcccccc00cccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,38),(0,58),(0,56)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0fff0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccc00cccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,56)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff0000ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ffff00000000,0xffffff00ffffff00],[]),
([0xffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaa00aa00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,59),(0,59),(0,9)]),
([0xf0f0f0f0f000f00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(2,60),(0,29)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffff00ff00],[]),
([0xaa00aa00aaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xccccffffcccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xffff0000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0fff0f0f0f0,0xff00ff00ff00ff00,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ffffff00ff00,0xffffff00ffffff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0fff0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,38)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ff00ff00,0xffffffffffff0000],[]),
([0xffffffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafafaf0faf0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,59)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaaaaffffaa00],[(0,9)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f3f3f0f3f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,60)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0f0fffff0f00],[(0,29)]),
([0xffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ffffff00],[])
]
def g1_L5 : Array (List (BitVec 64) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf8f8f8f8f8f8f8f8,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,0)]),
([0x4c4c4c4c4c4c4c4c,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,1)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff8888ffff8888,0xffffffff00000000],[(0,2)]),
([0x5f005f005f005f00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],[(1,3)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff88888888],[(0,4)]),
([0x5f5f5f5f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,5)]),
([0x8888888888888888,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,0),(2,1),(0,2),(2,6),(0,4),(2,5)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafafafafafa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xfffffffff0f0f0f0],[(2,7),(0,8),(0,9),(0,10)]),
([0xaaaaaaaaaaaaaaaa,0xc8c8c8c8c8c8c8c8,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,8),(0,11)]),
([0xe0e0e0e0e0e0e0e,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,12)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xee00ee00ee00ee00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],[(1,13)]),
([0xeeee0000eeee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(0,14)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xeeeeeeee00000000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,9),(0,15)]),
([0xeeeeeeee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,16)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xeeeeeeeeeeeeeeee,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(2,10),(2,11),(0,12),(0,17),(0,14),(0,15),(0,16)]),
([0xa0a0a0a00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,18),(0,9),(1,19),(0,19),(0,20)]),
([0xa0a0a0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,21)]),
([0xa0a0a0a0a0a0a0a,0x5050505050505050,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,22),(0,23)]),
([0xa0a0a0a0a0a0a0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,20),(0,21),(0,23)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff44444444],[(0,24)]),
([0xaaaaaaaaaaaaaaaa,0xafafafaf00000000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,25),(1,26),(0,26),(0,27)]),
([0x4444444444444444,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffcccccccc],[(0,28)]),
([0x4444444444444444,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,24),(2,27),(2,23),(0,28)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfaf0faf0faf0faf0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,29)]),
([0x4444cccc4444cccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,30)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaa00ffffaa00,0xffffffff00000000],[(0,31)]),
([0x5500ff005500ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],[(0,31)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffaa00aa00],[(0,32)]),
([0x5555ffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,33)]),
([0xaa00aa00aa00aa00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],[(1,34)]),
([0xaa00aa00aa00aa00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(2,29),(1,30),(0,29),(3,30),(0,32),(1,33)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffffff00ffffff00,0xffffffff00000000],[(0,35),(0,36)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaaaaffffaaaa,0xffffffffffff0000],[(1,37),(0,38)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffff0000ffff0000],[(1,38),(0,35),(0,39)]),
([0xffaaffaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,36)]),
([0xaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,40),(0,40),(1,41),(0,38),(0,42)]),
([0xaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,43)]),
([0xaaaa0000aaaa,0x5555000055550000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(0,34)]),
([0xaaaa0000aaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,42),(0,43)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff5500ffff5500,0xffffffff00000000],[(0,31),(1,44)]),
([0xaa00ff00aa00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],[(0,31)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff55005500],[(0,45)]),
([0xaaaaaaaaaaaaaaaa,0xaaaaffff00000000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,46)]),
([0x5500550055005500,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,45),(1,46)]),
([0x5500550055005500,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffffff00ff00],[(1,44)]),
([0xaaaaaaaa,0xaaaaaaaa00000000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,47)]),
([0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,48)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,49),(0,50),(1,50),(0,51),(1,51)]),
([0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,52),(0,53),(1,54),(0,55),(0,54),(1,55),(0,56)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xeeeeeeeecccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,57)]),
([0x44444444cccccccc,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,9),(0,53),(1,58),(0,58),(0,59)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaaaaffff0000],[(0,60),(0,61),(1,62),(0,63),(1,64)]),
([0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaaaaffff0000],[(2,54),(0,58),(0,54),(2,58),(0,65),(0,66),(0,67)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaff00ff00,0xffff0000ffff0000],[(0,68),(1,69),(0,61)]),
([0x55005500ff00ff00,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000],[(1,38),(1,70),(2,55),(0,55),(0,66)]),
([0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(0,47),(0,48),(2,49),(2,56),(0,57),(2,20),(0,59),(0,49),(0,56),(2,57),(0,20),(2,59),(0,60),(0,67),(0,71),(0,72),(0,73)]),
([0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffff00ffffff00],[(2,50),(0,50),(0,68),(1,42),(0,61)]),
([0xff000000ff00,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000],[(0,74),(0,75),(2,51),(0,51),(0,69)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,76)]),
([0x44444444cccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,77)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffaaaaffff0000,0xffffffff00000000],[(0,78)]),
([0x55005500ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],[(1,79)]),
([0xaaaaaaaa00000000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffaaaaaaaa],[(0,80),(0,81)]),
([0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(2,76),(0,77),(0,76),(2,77),(0,78),(0,82),(0,81),(0,47)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000,0xffffffffaaaaaaaa],[(0,81),(0,48)]),
([0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,9),(0,9),(1,38),(0,38),(0,75)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xcccccccceeeeeeee,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,83),(1,84),(0,84),(0,85)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xff00ff00ffaaffaa,0xffff0000ffff0000],[(0,86)]),
([0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(0,47),(0,75),(0,85),(2,21),(2,85),(0,21),(0,87),(0,88)]),
([0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffff00ffffff00],[(0,86),(1,43)]),
([0xaaaaaaaa,0xff000000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000],[(0,48)]),
([0xaaaaaaaa,0x5555555500000000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,80),(0,89)]),
([0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,47),(0,89)]),
([0x5555555500000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,75),(0,89)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffc0c0c0c0],[(0,90)]),
([0x3f3f3f3f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(1,91),(0,91),(0,92)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,93),(0,94),(0,95)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xfffffffff0f0f0f0],[(0,94),(0,96)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,90),(0,92),(0,95),(2,96),(0,96)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xfffffffffcfcfcfc],[(0,94),(0,97)]),
([0x303030300000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,98),(0,98),(1,99),(0,99),(0,100)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xffffff00ffffff00,0xffffffff00000000],[(0,95),(0,97),(0,100)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0c0cffff0c0c,0xffffffff00000000],[(0,101)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xcf00cf00cf00cf00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],[(1,102)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff0c0c0c0c],[(0,103)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xcfcfcfcf00000000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,98),(0,104)]),
([0xc0c0c0c0c0c0c0c,0x3030303030303030,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,93)]),
([0xc0c0c0c0c0c0c0c,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xfffffffff0f0f0f0],[(0,98),(0,105),(0,106)]),
([0xc0c0c0c0c0c0c0c,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,101),(2,107),(0,103),(2,104),(0,106)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffcc00ffffcc00,0xffffffff00000000],[(0,31),(1,108)]),
([0xf00ff000f00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],[(0,31)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffcc00cc00],[(0,109)]),
([0xf0fffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,110)]),
([0xaaaaaaaaaaaaaaaa,0xcc00cc00cc00cc00,0xf0f0f0f0f0f0f0f0,0xffccffccffccffcc,0xffff0000ffff0000,0xffffffff00000000],[(3,111)]),
([0xaaaaaaaaaaaaaaaa,0xcc00cc00cc00cc00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,109),(3,110)]),
([0xaaaaaaaaaaaaaaaa,0xcc00cc00cc00cc00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffffff00ff00],[(1,108)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffccffccffccffcc,0xffffff00ffffff00,0xffffffff00000000],[(0,112),(3,113)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffffccffcc],[(0,112)]),
([0xf0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,114),(1,115),(0,116),(0,113)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff0000cccc],[(0,117)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xff0fff0f00000000,0xffff0000ffff0000],[(1,116),(0,118),(0,119)]),
([0xcccc0000cccc,0x3333000033330000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffff00000000],[(2,111)]),
([0xcccc0000cccc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,117),(3,118)]),
([0xcccc0000cccc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[(2,116),(0,120)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f0f3f0f3f0f3f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,121)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0ccccc0c0cccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,122)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0f00ffff0f00,0xffffffff00000000],[(0,31)]),
([0xaaaaaaaaaaaaaaaa,0xcc00ff00cc00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],[(0,31)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff0f000f00],[(0,123)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xccccffff00000000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,124)]),
([0xf000f000f000f00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(2,121),(1,122),(0,123),(3,124)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,98),(1,116),(0,116),(0,125)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccc00000000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffcccccccc],[(2,126),(0,127)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccc00000000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(2,125),(0,127)]),
([0xaaaaaaaa88888888,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,9),(0,128),(1,129),(0,129),(0,130)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xfffffffff0f0f0f0],[(0,131),(0,132)]),
([0xf0f0f0f0c0c0c0c,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,98),(1,133),(0,133),(2,105),(0,134)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffcccccccc],[(2,10),(0,28),(0,130),(2,21),(2,96),(2,106),(0,135),(2,136),(2,125),(2,132),(0,97),(0,134),(0,137),(0,138)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffff00ffffff00,0xffffffffcccccccc],[(0,112),(1,139)]),
([0xff000000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffffcccccccc],[(0,140)]),
([0xffff0000cccc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,139)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000,0xffffffffcccccccc],[(0,127),(2,132)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffcccccccc],[(0,140)]),
([0xcccccccc,0x3333333300000000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,126),(0,141)]),
([0xcccccccc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,140),(0,141)]),
([0x88888888aaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,142)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f3f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,143),(0,144),(1,144),(0,145),(1,145)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcfcfcfcfcccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(3,146),(2,147),(2,146),(3,147),(0,148)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xcfcfcfcfcccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,149)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xc0c0c0c0cccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,98),(0,131),(1,150),(0,150),(0,151)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0f0fffff0000],[(0,152),(0,153),(1,154),(2,155),(1,156)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0f0fffff0000],[(2,146),(0,150),(0,157),(2,158),(0,159)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xff0fff0fff00ff00,0xffff0000ffff0000],[(0,160),(1,161),(0,153)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf000f000ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000],[(2,147),(1,116),(2,158),(1,162)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(0,20),(2,142),(2,143),(0,148),(0,149),(0,100),(0,151),(0,132),(2,140),(0,152),(0,159),(0,163),(0,164),(0,165)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffff00ffffff00],[(2,144),(0,160),(1,113),(0,153)]),
([0xff000000ff00,0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000],[(0,166),(0,125),(2,145),(0,161)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf3f3f3f3f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,167)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0cccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,131),(0,168)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0f0fffff0000,0xffffffff00000000],[(0,169)]),
([0xaaaaaaaaaaaaaaaa,0xcc00cc00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],[(1,170)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(2,167),(0,168),(0,169),(2,171),(0,132),(2,141)]),
([0xff000000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],[(0,31)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffff000000],[(0,172)]),
([0xffffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,173)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff000000ff000000,0xffffff00ffffff00,0xffffffff00000000],[(0,174),(0,172),(0,173)]),
([0xaaaaaa00aaaaaa00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(2,175),(0,176),(0,175),(2,176),(0,177),(0,178),(0,179)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffaaffffffaa,0xffffffff00000000],[(0,179),(0,180),(2,181),(2,180),(0,181),(0,182),(0,183),(0,184)]),
([0xaa000000aa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,72),(0,88),(0,185)]),
([0x5555550055555500,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,186),(0,187),(0,185),(0,188)]),
([0xaaaaaaaaaaaaaaaa,0xcccccc00cccccc00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,189),(2,190),(0,191),(0,135),(0,192)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffccffffffcc,0xffffffff00000000],[(0,191),(0,137),(2,164)]),
([0xcc000000cc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,193),(2,194),(0,195),(2,196),(0,197),(0,198)]),
([0xf0f0f000f0f0f00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(2,199),(0,200),(0,201),(2,202),(2,197),(0,136)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff0000000000,0xffffff00ffffff00,0xffffffff00000000],[(0,203)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffffffff00],[(0,182),(0,188),(0,204),(0,88),(0,192),(0,198),(0,137),(2,205),(2,192),(2,198),(2,137),(0,205),(0,203),(0,206)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000,0xffffffffffffff00],[(0,206)]),
([0xffffff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,207),(0,208)]),
([0xff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(0,72),(0,209),(2,210),(2,211),(0,212),(2,164),(0,213),(0,210),(0,211),(2,212),(0,164),(2,213),(0,206),(0,207)]),
([0xff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(2,214),(0,215),(0,214),(2,215),(0,206),(0,208)]),
([0xff000000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,216),(1,217)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xffffff00ffffff00,0xffffffff00000000],[(1,218)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffffff00ff00],[(0,219),(1,43),(0,112),(2,220),(2,112),(0,220),(0,207),(0,203)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffff00ffffff00,0xffffffffff00ff00],[(1,218)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000,0xffffffffff00ff00],[]),
([0xff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,221)]),
([0xffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00],[(0,42),(1,222),(0,223),(2,113),(2,223),(0,113),(0,207),(0,203)]),
([0xffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffff00ffffff00],[(1,221)]),
([0xffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffff00ffffff00,0xffffffffffffff00],[(1,224)]),
([0xff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffff00ffffff00],[(2,225),(0,225),(0,226)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffff00ffffff00,0xffffffffffff0000],[(0,207),(1,224)]),
([0xffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffff00ffffff00],[(0,226),(0,203)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffffffff00],[(0,207)]),
([0xff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,227),(0,227),(0,203)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,75),(0,48),(0,140),(2,125),(2,140),(0,125),(0,207),(0,203)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffff00ffffff00,0xffffffff00000000],[(0,221),(1,218)]),
([0xff000000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff0000ff00],[(0,216)]),
([0xff000000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffff00ff00000000],[(1,217)]),
([0xff000000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffffffff0000],[(1,221)]),
([0xff000000ff00,0xffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000],[(0,218)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff0000ff00],[(0,216)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xff00ffff00000000,0xffff0000ffff0000],[(0,217)]),
([0xff000000ff00,0xff000000ff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffffff00000000],[(0,174)]),
([0xff000000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffffff00ff00],[(0,221)]),
([0xff000000ff00,0xff00ff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000],[(1,218)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffff00ffff0000,0xffffffff00000000],[(0,31),(1,228)]),
([0xff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],[(0,31)]),
([0xffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,218)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xffff0000ffff0000,0xffffffffff00ff00],[(1,228),(1,229)]),
([0xaaaaaaaaaa00aa00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,230),(0,230),(1,38),(0,231),(0,37),(0,219)]),
([0xf0f0f0f0f000f00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(2,232),(1,116),(0,233),(3,120),(0,220)]),
([0xffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffffffffff0000],[]),
([0xffff0000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,224)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffffff00,0xffffffff00000000],[(0,31),(1,234)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff000000ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,31)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffff00ff00],[(0,221)]),
([0xff00ff00,0xff00ff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000],[(1,229),(1,234)]),
([0xaa00aa00aaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,222)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xccccffffcccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,223)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xff00ffffff00ff00,0xffff0000ffff0000],[(0,226)])
]
def g1_L6 : Array (List (BitVec 64) × List (ℕ × ℕ)) := Array.mk [
([0x8888888888888888,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,0),(2,1),(1,2),(2,3),(0,2),(3,3),(0,4),(2,5),(0,6)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xeeeeeeeeeeeeeeee,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(2,7),(2,8),(0,9),(0,10),(1,11),(1,10),(0,11),(0,12),(0,13),(0,14)]),
([0xa0a0a0a0a0a0a0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,15),(0,16),(0,17),(0,18)]),
([0x4444444444444444,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,19),(2,20),(2,17),(0,21),(0,22)]),
([0xaa00aa00aa00aa00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(2,23),(1,24),(0,23),(3,24),(0,25),(1,26),(0,27),(1,28),(0,29),(0,30)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],[(0,29),(0,31),(1,32),(0,33),(0,34)]),
([0xaaaa0000aaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,35),(0,36),(0,37),(0,38)]),
([0x5500550055005500,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,39),(1,40),(0,41),(1,42),(1,37),(0,43),(0,44)]),
([0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,45),(0,46),(2,47),(2,48),(0,49),(2,15),(0,50),(0,47),(0,48),(2,49),(0,15),(2,50),(1,51),(1,52),(0,53),(1,35),(0,54),(0,51),(0,52),(1,53),(0,35),(1,54),(0,55),(0,56),(1,56),(0,57),(1,57)]),
([0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(2,58),(0,59),(0,58),(2,59),(1,60),(0,61),(0,60),(1,61),(0,62),(0,45),(0,63)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],[(0,62),(0,64),(0,46)]),
([0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,45),(0,65),(0,66),(2,16),(2,66),(0,16),(0,67),(1,36),(1,67),(0,36),(0,68),(0,69),(1,69),(0,70),(1,70)]),
([0xaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,45),(0,71),(0,72)]),
([0x5555555500000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,65),(0,71),(0,73)]),
([0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,74),(0,75),(0,76),(2,77),(0,77),(0,78)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,76),(0,79),(0,80),(0,81)]),
([0xc0c0c0c0c0c0c0c,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(1,82),(2,83),(0,82),(3,83),(0,84),(2,85),(0,86),(0,87),(0,88)]),
([0xaaaaaaaaaaaaaaaa,0xcc00cc00cc00cc00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,89),(3,90),(0,91),(3,92),(0,93),(0,94),(0,95)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffccffccffccffcc,0xffff0000ffff0000,0xffffffff00000000],[(0,93),(0,96),(0,97),(3,98)]),
([0xcccc0000cccc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,99),(3,100),(0,101),(0,102),(0,103)]),
([0xf000f000f000f00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(2,104),(1,105),(0,106),(3,107),(0,108),(3,109),(3,101),(0,110)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccc00000000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(2,111),(0,112),(0,113)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffcccccccc],[(2,7),(0,21),(0,114),(2,16),(2,77),(2,87),(2,111),(2,115),(0,79),(0,116),(0,117),(0,118),(1,118),(0,119),(1,119),(0,97),(1,120),(1,97),(0,120)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0xffffffffcccccccc],[(0,112),(2,115),(0,121)]),
([0xcccccccc,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,122),(0,123),(0,124)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,15),(2,125),(2,126),(0,127),(0,128),(0,80),(0,129),(0,115),(2,122),(1,130),(1,131),(0,132),(1,98),(0,133),(0,130),(0,131),(1,132),(0,98),(1,133),(0,134),(0,135),(1,135),(0,136),(1,136)]),
([0xf0f0f0f00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(2,137),(0,138),(1,139),(2,140),(0,139),(3,140),(0,115),(2,123),(0,141)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff000000ff000000,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,142),(1,142),(0,143),(0,144),(0,145)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffffffff00000000],[(0,6),(0,14),(2,18),(0,22),(2,6),(2,14),(0,18),(2,22),(0,146),(0,147),(0,148),(0,149),(0,55),(0,63),(0,64),(0,68),(0,72),(0,73),(0,78),(0,81),(0,88),(2,88),(0,150),(0,151),(0,152),(2,153),(0,113),(0,117),(0,121),(0,124),(2,134),(2,141),(2,150),(2,151),(2,152),(0,153),(2,113),(2,117),(2,121),(2,124),(0,134),(0,141),(0,154),(0,155),(0,156),(0,157),(0,158),(0,159)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffff00ffffff00,0xffffffff00000000],[(0,30),(0,31),(1,38),(0,43),(0,56),(0,69),(0,94),(0,96),(1,102),(2,110),(0,118),(2,135),(2,94),(2,96),(3,102),(0,110),(2,118),(0,135),(1,142),(1,160),(0,161),(0,162),(0,163),(0,164),(0,165),(1,166),(1,167),(1,168),(0,169),(0,170)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffff00ffffff00,0xffffffff00000000],[(0,145),(0,160),(1,160),(1,171),(1,172),(0,171),(0,172),(0,173),(0,174)]),
([0xff000000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],[(0,175),(0,160),(1,176),(0,177),(0,178),(0,57),(0,70),(0,119),(2,136),(2,119),(0,136),(0,179),(0,180)]),
([0xff000000ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,176),(0,181),(1,182),(0,160),(0,183),(0,184),(0,185)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,186),(1,187),(1,188),(0,161),(0,189)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffffff00ff00],[(1,32),(0,44),(0,190),(1,36),(0,95),(1,103),(0,97),(2,191),(2,95),(3,103),(2,97),(0,191),(0,162),(0,163),(1,171),(0,184),(1,179),(1,188),(1,192),(0,173),(0,193)]),
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0xffffffffff00ff00],[(0,164),(0,189),(1,192)]),
([0xff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,194),(1,195),(0,196),(0,165),(0,197)]),
([0xffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000],[(0,35),(1,198),(0,199),(2,98),(2,199),(0,98),(0,200),(0,174),(0,192),(1,196),(0,166),(0,172),(0,167),(0,180),(1,185)]),
([0xffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,168),(0,192),(1,197)])
]
def g1_L7 : Array (List (BitVec 64) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],[(0,0),(0,1),(2,2),(0,3),(2,0),(2,1),(0,2),(2,3),(0,4),(0,5),(1,6),(0,7),(1,4),(1,5),(0,6),(1,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(2,16),(0,17),(0,18),(1,19),(2,20),(1,17),(1,18),(0,19),(3,20),(0,21),(0,22),(0,23),(0,24),(2,25),(2,26),(2,17),(2,18),(3,19),(0,20),(3,17),(3,18),(2,19),(1,20),(2,21),(2,22),(2,23),(2,24),(0,25),(0,26),(0,27),(0,28),(0,29),(1,29),(0,30),(0,31),(0,32),(1,31),(1,32),(0,33),(0,34),(0,35),(0,36),(1,37),(1,38),(1,33),(1,34),(1,35),(1,36),(0,37),(0,38)])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_2_0 : checkBlockP 64 jumps6 g1goal 4 g1_pow 2 g1_L2 (Array.mk []) 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_2 : ∀ i < g1_L2.size, checkNodeP 64 jumps6 g1goal 4 g1_pow 2 g1_L2 (Array.mk []) i = true := by
  intro i hi
  have hsz : g1_L2.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g1_chk_2_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_3_0 : checkBlockP 64 jumps6 g1goal 4 g1_pow 3 g1_L3 g1_L2 0 60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_3_1 : checkBlockP 64 jumps6 g1goal 4 g1_pow 3 g1_L3 g1_L2 60 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_3 : ∀ i < g1_L3.size, checkNodeP 64 jumps6 g1goal 4 g1_pow 3 g1_L3 g1_L2 i = true := by
  intro i hi
  have hsz : g1_L3.size = 61 := by decide +kernel
  have hi' : i < 61 := hsz ▸ hi
  by_cases h0 : i < 60
  · exact checkBlockP_at g1_chk_3_0 i (by omega) (by omega)
  ·
    exact checkBlockP_at g1_chk_3_1 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_4_0 : checkBlockP 64 jumps6 g1goal 4 g1_pow 4 g1_L4 g1_L3 0 60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_4_1 : checkBlockP 64 jumps6 g1goal 4 g1_pow 4 g1_L4 g1_L3 60 60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_4_2 : checkBlockP 64 jumps6 g1goal 4 g1_pow 4 g1_L4 g1_L3 120 60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_4_3 : checkBlockP 64 jumps6 g1goal 4 g1_pow 4 g1_L4 g1_L3 180 55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_4 : ∀ i < g1_L4.size, checkNodeP 64 jumps6 g1goal 4 g1_pow 4 g1_L4 g1_L3 i = true := by
  intro i hi
  have hsz : g1_L4.size = 235 := by decide +kernel
  have hi' : i < 235 := hsz ▸ hi
  by_cases h0 : i < 60
  · exact checkBlockP_at g1_chk_4_0 i (by omega) (by omega)
  ·
    by_cases h1 : i < 120
    · exact checkBlockP_at g1_chk_4_1 i (by omega) (by omega)
    ·
      by_cases h2 : i < 180
      · exact checkBlockP_at g1_chk_4_2 i (by omega) (by omega)
      ·
        exact checkBlockP_at g1_chk_4_3 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_5_0 : checkBlockP 64 jumps6 g1goal 4 g1_pow 5 g1_L5 g1_L4 0 60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_5_1 : checkBlockP 64 jumps6 g1goal 4 g1_pow 5 g1_L5 g1_L4 60 60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_5_2 : checkBlockP 64 jumps6 g1goal 4 g1_pow 5 g1_L5 g1_L4 120 60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_5_3 : checkBlockP 64 jumps6 g1goal 4 g1_pow 5 g1_L5 g1_L4 180 21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_5 : ∀ i < g1_L5.size, checkNodeP 64 jumps6 g1goal 4 g1_pow 5 g1_L5 g1_L4 i = true := by
  intro i hi
  have hsz : g1_L5.size = 201 := by decide +kernel
  have hi' : i < 201 := hsz ▸ hi
  by_cases h0 : i < 60
  · exact checkBlockP_at g1_chk_5_0 i (by omega) (by omega)
  ·
    by_cases h1 : i < 120
    · exact checkBlockP_at g1_chk_5_1 i (by omega) (by omega)
    ·
      by_cases h2 : i < 180
      · exact checkBlockP_at g1_chk_5_2 i (by omega) (by omega)
      ·
        exact checkBlockP_at g1_chk_5_3 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_6_0 : checkBlockP 64 jumps6 g1goal 4 g1_pow 6 g1_L6 g1_L5 0 39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_6 : ∀ i < g1_L6.size, checkNodeP 64 jumps6 g1goal 4 g1_pow 6 g1_L6 g1_L5 i = true := by
  intro i hi
  have hsz : g1_L6.size = 39 := by decide +kernel
  have hi' : i < 39 := hsz ▸ hi
  exact checkBlockP_at g1_chk_6_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_7_0 : checkBlockP 64 jumps6 g1goal 4 g1_pow 7 g1_L7 g1_L6 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_7 : ∀ i < g1_L7.size, checkNodeP 64 jumps6 g1goal 4 g1_pow 7 g1_L7 g1_L6 i = true := by
  intro i hi
  have hsz : g1_L7.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g1_chk_7_0 i (by omega) (by omega)
theorem g1_L2_sound : ∀ i < g1_L2.size, ¬ live (basicOps 64) g1goal 2 (g1_L2[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_G_valid (fun j hj => by simp at hj) g1_chk_2
theorem g1_L3_sound : ∀ i < g1_L3.size, ¬ live (basicOps 64) g1goal 3 (g1_L3[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_G_valid g1_L2_sound g1_chk_3
theorem g1_L4_sound : ∀ i < g1_L4.size, ¬ live (basicOps 64) g1goal 4 (g1_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_G_valid g1_L3_sound g1_chk_4
theorem g1_L5_sound : ∀ i < g1_L5.size, ¬ live (basicOps 64) g1goal 5 (g1_L5[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_G_valid g1_L4_sound g1_chk_5
theorem g1_L6_sound : ∀ i < g1_L6.size, ¬ live (basicOps 64) g1goal 6 (g1_L6[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_G_valid g1_L5_sound g1_chk_6
theorem g1_L7_sound : ∀ i < g1_L7.size, ¬ live (basicOps 64) g1goal 7 (g1_L7[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_G_valid g1_L6_sound g1_chk_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_sublists : rows6.sublists.filter (fun ws => cover 64 jumps6 g1goal ws) = [rows6] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g1_top_match : sameSet (rows6.map (actB 64 (g1_pow[0]?.getD []))) (g1_L7[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g1_no_build : ¬ build (basicOps 64) g1goal 7 rows6.toFinset :=
  no_build_of_top g1_G_valid (by decide) g1_sublists g1_top_match (g1_L7_sound 0 (by decide))

def tab7 : BitVec 128 := w128 0x1515155515151557 0x1555155515551557

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev W7 := BitVec 128
abbrev basicOps7 (a b : W7) : Finset W7 := (ops 128 a b).toFinset

def holds (av : Finset W7) (z : W7) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W7} {z a : W7} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | ⟨u, hu, he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u, Finset.mem_insert_of_mem hu, he⟩)

theorem holds_not {av : Finset W7} {z : W7} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl | rfl | ⟨a, ha, he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he | he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W7) (z : W7) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps7 a b, holds (insert w av) z

theorem reachable_not {av : Finset W7} {z : W7} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h | ⟨a, ha, b, hb, ne, w, hop, hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a, ha, b, hb, ne, w, hop, holds_not hw⟩

theorem and_reach {av : Finset W7} {x y : W7} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W7) := .inl rfl
  have oldx := hx
  rcases hx with rfl | rfl | ⟨a, ha, ea⟩
  · rw [show (0 : W7) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 128 &&& y); rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl | rfl | ⟨b, hb, eb⟩
  · rw [show x &&& (0 : W7) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 128); rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea | ea <;> rcases eb with eb | eb <;> rw [ea, eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a, ha, .inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a, ha, .inr rfl⟩))
  have add (w : W7) (hw : w ∈ basicOps7 a b) (z : W7) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a, ha, b, hb, h, w, hw, .inr (.inr ⟨w, Finset.mem_insert_self .., hz⟩)⟩
  rcases ea with ea | ea <;> rcases eb with eb | eb <;> rw [ea, eb]
  · exact add _ (by simp [basicOps7, ops] : a &&& b ∈ basicOps7 a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps7, ops] : a &&& ~~~b ∈ basicOps7 a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps7, ops] : b &&& ~~~a ∈ basicOps7 a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps7, ops] : a ||| b ∈ basicOps7 a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W7} {x y : W7} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit7 (k : Fin 128) (z : W7) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit7 (w : List W7) (i : ℕ) (k : Fin 128) :
    (w.map (bit7 k)).getD i false = bit7 k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt h), bit7]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W7) (g : Gate) : W7 := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem action_spec (w : List W7) (g : Gate) (hg : legal g) (k : Fin 128) :
    step (w.map (bit7 k)) g = (w ++ [action w g]).map (bit7 k) := by
  obtain ⟨op, args⟩ := g; obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop; change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W7)[k.val] = false := by simp
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [step, List.map_cons, List.map_nil, read_bit7, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq,
      Bool.and_true, Bool.or_false, bit7, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not,
      bit0, Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W7} {w : List W7} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]; exact .inl rfl

theorem gate_reach (w : List W7) (av : Finset W7) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op, args⟩ := g; obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop; change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl | rfl <;> simp only [isBinary, Bool.false_eq_true, ite_false, ite_true,
    action, List.head?_nil, List.head?_cons, List.map_nil, List.map_cons, List.foldr_nil, List.foldr_cons,
    Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
    show ∀ x : W7, x ||| (0 : W7) = x from fun x => BitVec.or_zero,
    show ∀ x : W7, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W7) (av : Finset W7) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit7 k))).getD out false = bit7 k tab7) :
    ∃ t, (t = tab7 ∨ t = ~~~tab7) ∧ build basicOps7 t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = tab7 := by
      apply BitVec.eq_of_getElem_eq; intro i hi
      simpa only [List.foldl_nil, read_bit7, bit7] using he ⟨i, hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero | ones | ⟨t, ht, eq | eq⟩
    · exact False.elim ((by decide +kernel : tab7 ≠ 0) zero)
    · exact False.elim ((by decide +kernel : tab7 ≠ ~~~0) ones)
    · exact ⟨t, .inl eq.symm, ht⟩
    · exact ⟨t, .inr (by simpa only [BitVec.not_not] using congrArg (fun w : W7 => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit7 k))).getD out false = bit7 k tab7 := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W7) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg, Bool.false_eq_true, ite_false] at stepClass
      simpa [binaryCost, neg] using cont av hw stepClass
    · simp only [neg, ite_true] at stepClass
      have len : binaryCost (g :: gs) = binaryCost gs + 1 := by simp [binaryCost, neg]
      rw [len]
      rcases stepClass with existing | ⟨a, ha, b, hb, ne, new, op, rep⟩
      · obtain ⟨t, ht, run⟩ := cont av hw existing
        exact ⟨t, ht, Or.inl run⟩
      · obtain ⟨t, ht, run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t, ht, Or.inr ⟨a, ha, b, hb, ne, new, op, run⟩⟩

set_option maxHeartbeats 0 in
theorem projS128_tab : projS 128 (List.range 128) tab7 = goal7 := by decide +kernel

set_option maxHeartbeats 0 in
theorem projS128_rows : rows7.all (fun w => projS 128 (List.range 128) w == 0 ||
    rows7.contains (projS 128 (List.range 128) w)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cut_rows (c : Bool) : rows7.all (fun w => projS 64 (idxOf c) w == 0 ||
    rows6.contains (projS 64 (idxOf c) w)) = true := by cases c <;> decide +kernel

set_option maxHeartbeats 0 in
theorem cut_goal0 : projS 64 (idxOf false) goal7 = g0goal := by decide +kernel
set_option maxHeartbeats 0 in
theorem cut_goal1 : projS 64 (idxOf true) goal7 = g1goal := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows7_sublists : rows7.sublists.filter (fun ws => cover 128 jumps7 goal7 ws) = [rows7] := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem ind0 : Indep x0w := by unfold Indep; decide +kernel
set_option maxHeartbeats 0 in
theorem ind1 : Indep x1w := by unfold Indep; decide +kernel
set_option maxHeartbeats 0 in
theorem ind2 : Indep x2w := by unfold Indep; decide +kernel
set_option maxHeartbeats 0 in
theorem ind3 : Indep x3w := by unfold Indep; decide +kernel
set_option maxHeartbeats 0 in
theorem ind4 : Indep x4w := by unfold Indep; decide +kernel
set_option maxHeartbeats 0 in
theorem ind5 : Indep x5w := by unfold Indep; decide +kernel

theorem rows7_indep : ∀ w ∈ rows7.toFinset, w ≠ x6w → Indep w := by
  intro w hw hne
  have hw' := List.mem_toFinset.mp hw
  simp only [rows7, List.mem_cons, List.not_mem_nil, or_false] at hw'
  rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ind0
  · exact ind1
  · exact ind2
  · exact ind3
  · exact ind4
  · exact ind5
  · exact absurd rfl hne

set_option maxHeartbeats 0 in
theorem x6_mem : x6w ∈ rows7.toFinset :=
  List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))))))

theorem range128_len : (List.range 128).length = 128 := by simp
theorem range128_lt : ∀ i ∈ List.range 128, i < 128 := fun i hi => List.mem_range.mp hi

theorem bound (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g) (f : (Fin 7 → Bool) → Bool)
    (hf : ∀ k : Fin 128, f (fun i => (rows7.getD i.val 0)[k.val]) = tab7[k.val])
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = f x) :
    9 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ rows7, holds rows7.toFinset u := fun u hu =>
    .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 128) :
      (gs.foldl step (rows7.map (bit7 k))).getD o false = bit7 k tab7 := by
    let x (i : Fin 7) : Bool := bit7 k (rows7.getD i.val 0)
    have same : List.ofFn x = rows7.map (bit7 k) := by
      apply List.ext_getElem
      · simp [rows7]
      · intro i hi hj
        have hlt : i < rows7.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs, o⟩ (rows7.map (bit7 k)) = bit7 k tab7
    rw [← same, he]
    exact hf k
  obtain ⟨t, ht, run⟩ := compile gs o hg rows7 rows7.toFinset init evaluate
  obtain ⟨s, hs, hl⟩ := compress (build_mono_k low run)
  have hpt : projS 128 (List.range 128) t = goal7 := by
    rcases ht with rfl | rfl
    · exact projS128_tab
    · rw [projS_not 128 (by decide) (List.range 128) range128_len range128_lt]
      exact projS128_tab
  have hb128 := live_restrict (by decide : 0 < 128) (List.range 128) range128_len range128_lt
    (fun a b z hz => List.mem_toFinset.mp hz) hpt (by decide +kernel : goal7 ≠ 0) hl
  have hsub : nonZeroImg (projS 128 (List.range 128)) s ⊆ rows7.toFinset := by
    intro u hu
    simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image] at hu
    obtain ⟨hne, v, hv, rfl⟩ := hu
    have h1 := List.all_eq_true.mp projS128_rows v (List.mem_toFinset.mp (hs hv))
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h1
    exact List.mem_toFinset.mpr (h1.resolve_left hne)
  have hbuild : build (basicOps 128) goal7 9 rows7.toFinset :=
    build_mono_k (Nat.sub_le _ _) (build_mono_av hsub hb128)
  obtain ⟨s', hs', hl'⟩ := compress hbuild
  let ws := rows7.filter (· ∈ s')
  have hsubl : ws.Sublist rows7 := List.filter_sublist
  have heq : ws.toFinset = s' := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs' hw)
  have hcov : cover 128 jumps7 goal7 ws = true := live_cover (heq.symm ▸ hl')
  have hmem : ws ∈ rows7.sublists.filter (fun zs => cover 128 jumps7 goal7 zs) :=
    List.mem_filter.mpr ⟨List.mem_sublists.mpr hsubl, hcov⟩
  rw [rows7_sublists, List.mem_singleton] at hmem
  have hs_eq : s' = rows7.toFinset := by rw [← heq, hmem]
  rw [hs_eq] at hl'
  obtain ⟨c, j, hj, hbd⟩ := ge_main 9 rows7.toFinset x6_mem rows7_indep hl'
  have hsub6 : nonZeroImg (projS 64 (idxOf c)) rows7.toFinset ⊆ rows6.toFinset := by
    intro u hu
    simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image] at hu
    obtain ⟨hne, v, hv, rfl⟩ := hu
    have h1 := List.all_eq_true.mp (cut_rows c) v (List.mem_toFinset.mp hv)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h1
    exact List.mem_toFinset.mpr (h1.resolve_left hne)
  have h7 := build_mono_k (show j ≤ 7 by omega) (build_mono_av hsub6 hbd)
  cases c
  · rw [cut_goal0] at h7; exact g0_no_build h7
  · rw [cut_goal1] at h7; exact g1_no_build h7

def stepB (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem mono_wires : ∀ (gs : List Gate), (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    ∀ w w' : List Bool, w.length = w'.length →
    (∀ i, w.getD i false = true → w'.getD i false = true) →
    ∀ i, (gs.foldl stepB w).getD i false = true → (gs.foldl stepB w').getD i false = true
  | [], _, _, _, _, h => h
  | g :: gs, hop, w, w', hl, h => by
    have hv : g.op.eval (g.inputs.map fun i => w.getD i false) = true →
        g.op.eval (g.inputs.map fun i => w'.getD i false) = true := by
      rcases hop g (List.mem_cons_self) with hgo | hgo
      · rw [hgo]
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
        intro hall x hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact h a (hall _ ⟨a, ha, rfl⟩)
      · rw [hgo]
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
        rintro ⟨x, ⟨a, ha, rfl⟩, hx⟩
        exact ⟨_, ⟨a, ha, rfl⟩, h a hx⟩
    apply mono_wires gs (fun g' hg' => hop g' (List.mem_cons_of_mem _ hg')) (stepB w g) (stepB w' g)
    · simp [stepB, hl]
    · intro i hi
      unfold stepB at hi ⊢
      by_cases hj : i = w.length
      · subst hj
        rw [getD_snoc_eq] at hi
        rw [hl, getD_snoc_eq]
        exact hv hi
      · rw [getD_snoc_ne _ _ _ _ hj] at hi
        rw [getD_snoc_ne _ _ _ _ (by omega)]
        exact h i hi

theorem ofFn_false_getD (i : ℕ) : (List.ofFn fun _ : Fin 7 => false).getD i false = false := by
  by_cases h : i < 7
  · interval_cases i <;> rfl
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem has_not (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g) (f : (Fin 7 → Bool) → Bool)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = f x)
    (h0 : f (fun _ => false) = true) (h1 : f (fun _ => true) = false) :
    ∃ g ∈ gs, g.op = GateOp.not := by
  by_contra hno
  push_neg at hno
  have hop : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hgm
    rcases (hg g hgm).1 with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd e (hno g hgm)
  have e0 := he (fun _ => false)
  have e1 := he (fun _ => true)
  rw [h0] at e0
  rw [h1] at e1
  have m := mono_wires gs hop (List.ofFn fun _ : Fin 7 => false) (List.ofFn fun _ : Fin 7 => true)
    (by simp) (fun i hi => by rw [ofFn_false_getD] at hi; exact absurd hi (by decide)) o e0
  change (gs.foldl stepB (List.ofFn fun _ : Fin 7 => true)).getD o false = false at e1
  rw [e1] at m
  exact absurd m (by decide)

def upperCircuit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 9]⟩,
    ⟨.or, [3, 6]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [0, 14]⟩,
    ⟨.and, [12, 15]⟩, ⟨.not, [16]⟩], 17⟩

end PEqualNP.Outside.V_meta_95136__k11_aux

open PEqualNP.Outside.V_meta_95136__k11_aux PEqualNP.CircuitLowerBounds in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_95136__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023258817032628533286873666474546519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023258817032628533286873666474546519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  refine ⟨⟨upperCircuit, ?_, by decide, by decide +kernel⟩, ?_⟩
  · simp [upperCircuit, PEqualNP.MetaComplexity.FanInTwo]
  · rintro t ⟨C, hfan, hsz, hev⟩
    have hleg : ∀ g ∈ C.gates, legal g := fun g hg => by
      have hf := (hfan g hg)
      refine ⟨?_, hf.2⟩
      simpa using hf.1
    have hb := bound C.gates C.output hleg _ (by decide +kernel) hev
    obtain ⟨g, mem, op⟩ := has_not C.gates C.output hleg _ hev (by decide +kernel) (by decide +kernel)
    have short : binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, mem, by simp [isBinary, op]⟩
    have hsz' : C.gates.length ≤ t := hsz
    omega
