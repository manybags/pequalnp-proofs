import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_99434__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282365574059699780095512842326769664 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18445336677299842048 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4278111360 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (65152 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 6 → Bool) : Bool := (18446744052234710016 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 5 → Bool) : Bool := (4294901632 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 4 → Bool) : Bool := (65152 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [15, 14]⟩], 16⟩

def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upperHalf : HasCircuitSize 7 f_0 10 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega



theorem hasConst_of_mem {b : Bool} {vs : List WVal} (h : .inl b ∈ vs) : hasConst b vs = true := by
  induction vs with
  | nil => simp at h
  | cons v r ih =>
    rcases List.mem_cons.1 h with rfl | hr
    · simp [hasConst]
    · cases v <;> simp [hasConst, ih hr]

theorem foldl_stepGate_map_len (n : ℕ) (gs : List Gate) (a : List Gate × List WVal) :
    (gs.foldl (stepGate n) a).2.length = a.2.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    rw [List.foldl_cons, ih, hv, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem foldl_stepGate_preserves_const (n : ℕ) (gs : List Gate) (a : List Gate × List WVal)
    (u : ℕ) (b : Bool) (hlt : u < a.2.length) (hm : a.2.getD u (.inl false) = .inl b) :
    (gs.foldl (stepGate n) a).2.getD u (.inl false) = .inl b := by
  induction gs generalizing a with
  | nil => exact hm
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    apply ih
    · rw [hv]; simp; omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem stepGate_const_out (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (c : Bool)
    (hm : m.getD u (.inl false) = .inl c)
    (hc : (g.op = .and → c = false) ∧ (g.op = .or → c = true)) :
    ∃ b1 : Bool, (stepGate n (gs', m) g).1 = gs' ∧ (stepGate n (gs', m) g).2 = m ++ [.inl b1] := by
  rcases hg with ⟨hop, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · have hcf : c = false := hc.1 hop
    subst hcf
    simp only [usedInputs, hop] at hu
    have hmem : .inl false ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst false (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨false, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · have hct : c = true := hc.2 hop
    subst hct
    simp only [usedInputs, hop] at hu
    have hmem : .inl true ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst true (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨true, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      exact ⟨!c, by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm], by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]⟩

theorem list_split_first_used (u : ℕ) (gs : List Gate) (h : ∃ g ∈ gs, u ∈ usedInputs g) :
    ∃ pre g post, gs = pre ++ g :: post ∧ (∀ g0 ∈ pre, u ∉ usedInputs g0) ∧ u ∈ usedInputs g := by
  induction gs with
  | nil => rcases h with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    by_cases hgu : u ∈ usedInputs g
    · exact ⟨[], g, rest, rfl, by simp, hgu⟩
    · have hrest : ∃ g0 ∈ rest, u ∈ usedInputs g0 := by
        rcases h with ⟨g0, hg0, hu0⟩
        rcases List.mem_cons.1 hg0 with rfl | hr
        · exact absurd hu0 hgu
        · exact ⟨g0, hr, hu0⟩
      obtain ⟨pre, g1, post, hsplit, hpre, hg1⟩ := ih hrest
      refine ⟨g :: pre, g1, post, by simp [hsplit], ?_, hg1⟩
      intro g0 hg0
      rcases List.mem_cons.1 hg0 with rfl | hr
      · exact hgu
      · exact hpre g0 hr

theorem wires_eq_of_unused2 (u1 u2 : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, u1 ∉ usedInputs g ∧ u2 ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (heq : ∀ k, k ≠ u1 → k ≠ u2 → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ u1 → k ≠ u2 → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, u1 ∉ usedInputs g0 ∧ u2 ∉ usedInputs g0 :=
      fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi.1) (Ne.symm hgi.2)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · intro k hk1 hk2
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk1 hk2
      · rfl
      · rfl

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc0 : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (hnc1 : ∃ x1 x2 : Fin n → Bool, f (insertBit i true x1) ≠ f (insertBit i true x2))
    (lb : ℕ)
    (hsub0 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i false x)) t' → lb ≤ t')
    (hsub1 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i true x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
    by_contra hno
    push Not at hno
    have hout_ne : C.output ≠ i.val := by
      intro heq_out
      rcases hnc0 with ⟨x1, x2, hne⟩
      have hsim0 := foldl_stepGate_inv n (List.ofFn x1) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x1)) [] (initMap n i.val false) (initMap_simInv n i false x1)
      have hsim1 := foldl_stepGate_inv n (List.ofFn x2) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x2)) [] (initMap n i.val false) (initMap_simInv n i false x2)
      have hmi : (initMap n i.val false).getD i.val (.inl false) = .inl false := by
        rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
      have hfin := foldl_stepGate_preserves_const n C.gates ([], initMap n i.val false) i.val false (by simp [initMap]; omega) hmi
      have h1 : f (insertBit i false x1) = false := by
        rw [← hev (insertBit i false x1)]; unfold Circuit.eval Circuit.wires
        rw [hsim0.2.2.2 C.output, heq_out, hfin]; rfl
      have h2 : f (insertBit i false x2) = false := by
        rw [← hev (insertBit i false x2)]; unfold Circuit.eval Circuit.wires
        rw [hsim1.2.2.2 C.output, heq_out, hfin]; rfl
      exact hne (h1.trans h2.symm)
    rcases hdep with ⟨x0, hne⟩
    have h01 := wires_eq_of_unused i.val C.gates hno
      (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
      (by simp) (by simp; omega) (by
        intro k hk
        by_cases hkn : k < n + 1
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_ofFn, insertBit, hk, dite_false]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
    have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
      h01 C.output hout_ne
    rw [hev, hev] at hsame_ev
    exact hne hsame_ev
  obtain ⟨pre, g1, post, hsplit, hpre_un, hg1_u⟩ := list_split_first_used i.val C.gates hused
  let c : Bool := match g1.op with | .or => true | _ => false
  have hc_cond : (g1.op = .and → c = false) ∧ (g1.op = .or → c = true) := by
    cases hop : g1.op <;> simp [c, hop]
  have hnc_c : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2) := by
    cases c with
    | false => exact hnc0
    | true => exact hnc1
  have hsub_c : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t' := by
    cases c with
    | false => exact hsub0
    | true => exact hsub1
  set acc0 := pre.foldl (stepGate n) ([], initMap n i.val c) with hacc0_def
  set acc1 := stepGate n acc0 g1 with hacc1_def
  set res := post.foldl (stepGate n) acc1 with hres_def
  have hres_eq : C.gates.foldl (stepGate n) ([], initMap n i.val c) = res := by
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_eq] using h
  have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
    rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
  have hacc0_len : acc0.2.length = n + 1 + pre.length := by
    rw [hacc0_def, foldl_stepGate_map_len]; simp [initMap]
  have hacc0_i : acc0.2.getD i.val (.inl false) = .inl c :=
    foldl_stepGate_preserves_const n pre ([], initMap n i.val c) i.val c (by simp [initMap]; omega) hmi
  have hg1_v : ValidGateOp g1 := hgs g1 (by rw [hsplit]; simp)
  have hpost_v : ∀ g ∈ post, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  obtain ⟨b1, hacc1_g, hacc1_m⟩ := stepGate_const_out n acc0.1 acc0.2 g1 hg1_v i.val hg1_u c hacc0_i hc_cond
  have hacc1_len : acc1.2.length = n + 1 + pre.length + 1 := by
    rw [hacc1_def, hacc1_m, List.length_append, List.length_singleton, hacc0_len]
  have hacc1_i : acc1.2.getD i.val (.inl false) = .inl c := by
    rw [hacc1_def, hacc1_m, getD_of_lt_append _ _ _ i.val (by omega), hacc0_i]
  set w1 : ℕ := n + 1 + pre.length
  have hacc1_w1 : acc1.2.getD w1 (.inl false) = .inl b1 := by
    rw [hacc1_def, hacc1_m, list_getD_append_right]
    simp [hacc0_len, w1]
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc_c with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hout_ne_i : C.output ≠ i.val := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 i.val c (by omega) hacc1_i
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hout_ne_w1 : C.output ≠ w1 := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 w1 b1 (by omega) hacc1_w1
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hpost_used : ∃ g2 ∈ post, i.val ∈ usedInputs g2 ∨ w1 ∈ usedInputs g2 := by
      by_contra hno
      push Not at hno
      rcases hdep with ⟨x0, hne⟩
      let w0_init := List.ofFn (insertBit i false x0)
      let w1_init := List.ofFn (insertBit i true x0)
      have hpre_eq := wires_eq_of_unused i.val pre hpre_un w0_init w1_init
        (by simp [w0_init, w1_init]) (by simp [w0_init]; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp [w0_init]; omega), List.getD_eq_getElem _ _ (by simp [w1_init]; omega)]
            simp only [w0_init, w1_init, List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp [w0_init]; omega), List.getD_eq_default _ _ (by simp [w1_init]; omega)])
      let wf0 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w0_init
      let wf1 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1_init
      have hlen_wf0 : wf0.length = w1 := by
        have := wires_length pre w0_init; simpa [Circuit.wires, wf0, w0_init, w1] using this
      have hlen_wf1 : wf1.length = w1 := by
        have := wires_length pre w1_init; simpa [Circuit.wires, wf1, w1_init, w1] using this
      let wg0 := wf0 ++ [g1.op.eval (g1.inputs.map fun u => wf0.getD u false)]
      let wg1 := wf1 ++ [g1.op.eval (g1.inputs.map fun u => wf1.getD u false)]
      have hwg_eq : ∀ k, k ≠ i.val → k ≠ w1 → wg0.getD k false = wg1.getD k false := by
        intro k hki hkw1
        simp only [wg0, wg1, list_getD_append_right, hlen_wf0, hlen_wf1, hkw1, ite_false]
        split_ifs
        · exact hpre_eq k hki
        · rfl
      have hpost_eq := wires_eq_of_unused2 i.val w1 post hno wg0 wg1 (by simp [wg0, wg1, hlen_wf0, hlen_wf1]) hwg_eq
      have hsame_ev : C.eval w0_init = C.eval w1_init := by
        unfold Circuit.eval Circuit.wires
        rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
        exact hpost_eq C.output hout_ne_i hout_ne_w1
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hacc0_g_le : acc0.1.length ≤ pre.length := by
      have := foldl_stepGate_len_le n pre ([], initMap n i.val c)
      simpa [hacc0_def] using this
    have hacc1_g_le : acc1.1.length ≤ pre.length := by
      rw [hacc1_def, hacc1_g]; exact hacc0_g_le
    have hres_drop : res.1.length + 1 ≤ acc1.1.length + post.length := by
      rcases hpost_used with ⟨g2, hg2, hiu | hw1u⟩
      · exact foldl_stepGate_drops n post hpost_v i.val c acc1.1 acc1.2 (by omega) hacc1_i ⟨g2, hg2, hiu⟩
      · exact foldl_stepGate_drops n post hpost_v w1 b1 acc1.1 acc1.2 (by omega) hacc1_w1 ⟨g2, hg2, hw1u⟩
    have hlen_C : C.gates.length = pre.length + 1 + post.length := by
      rw [hsplit]; simp; omega
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub_c res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega


noncomputable section

abbrev Cont2 := Trie → Nat → Bool → Nat → Nat → Bool

def findBit (R : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun lo => lo)
    (fun i ih lo =>
      ih (Bool.rec lo (Nat.add lo (Nat.shiftLeft 1 i))
        (Nat.ble (Nat.shiftLeft 1 (Nat.add lo (Nat.shiftLeft 1 i))) R)))
    12 0

def stepRead2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F)
    (Nat.beq id (nat_lit 0))

def stepR2 (k : Cont2) (db : Trie) (id C F R : Nat) : Bool :=
  Bool.rec
    (Bool.rec false (k db id true C (setBit F (neg (findBit R))))
      (Nat.beq R (Nat.shiftLeft (nat_lit 1) (findBit R))))
    (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C (nat_lit 0)))
    (Nat.beq R (nat_lit 0))

def stepHint2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F))) (db.get (Nat.land x 2047))

def tokenStep2 (k : Cont2) (x : Nat) : Cont2 := fun db id mode C F =>
  Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode

def stop2 : Cont2 := fun _ _ _ _ _ => false

def runWord2 (W M fuel w : Nat) (k : Cont2) : Cont2 :=
  Nat.rec (motive := fun _ => Nat → Cont2) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep2 (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def runW2 (e : Cont2) (W : Nat) (words : List Nat) : Cont2 :=
  List.rec (motive := fun _ => Cont2) e
    (fun w _ k => runWord2 W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

end

section Soundness

variable (a : Nat → Bool)

def HintInv2 (C F : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) → BitsFalse a F

def Good2 (Q : Prop) (k : Cont2) : Prop :=
  ∀ db id mode C F, db.All (MaskSat a) → (mode = true → HintInv2 a C F) →
    k db id mode C F = true → Q

theorem stop2_good (Q : Prop) : Good2 a Q stop2 := by
  intro _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop2])

theorem tokenStep2_good {Q : Prop} {k : Cont2} (hk : Good2 a Q k) (x : Nat) :
    Good2 a Q (tokenStep2 k x) := by
  intro db id mode C F hdb hinv h
  change Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x 0))
      (k db (Nat.succ x) false C F) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C hdb (fun _ hC => hC) h
    · rw [hi] at h
      exact hk db _ false C F hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    change Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F)))
      (db.get (Nat.land x 2047)) = true at h
    cases hg : db.get (Nat.land x 2047) with
    | none => rw [hg] at h; exact absurd h (by simp)
    | some D =>
      rw [hg] at h
      have hD : MaskSat a D := Trie.All.get hdb hg
      change Bool.rec
        (Bool.rec false (k db id true C (setBit F (neg (findBit (Nat.xor D (Nat.land D F))))))
          (Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))))
        (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C 0))
        (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
      cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
      · rw [hU] at h
        cases hu : Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))
        · rw [hu] at h; exact absurd h (by simp)
        · rw [hu] at h
          refine hk db id true C _ hdb (fun _ hC => ?_) h
          have hF := hinv hC
          obtain ⟨w, hw, hwv⟩ := witness_U a hF hD
          rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | hl
          · exact hF l hl
          · rw [← hl, hw, litVal_neg, hwv]; rfl
      · rw [hU] at h
        have hCsat : MaskSat a C := by
          apply Classical.byContradiction
          intro hn
          have hC : ∀ y, bit C y = true → litVal a y = false := by
            intro y hy
            cases hv : litVal a y
            · rfl
            · exact absurd ⟨y, hy, hv⟩ hn
          obtain ⟨w, hw, _⟩ := witness_U a (hinv hC) hD
          rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
          exact absurd hw (by simp)
        cases hC0 : Nat.beq C 0
        · rw [hC0] at h
          exact hk _ _ false 0 0
            (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
        · obtain ⟨w, hw, _⟩ := hCsat
          rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
          exact absurd hw (by simp)

theorem runWord2_good {Q : Prop} (W M : Nat) {k : Cont2} (hk : Good2 a Q k) :
    ∀ fuel w, Good2 a Q (runWord2 W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good2 a Q (Bool.rec (tokenStep2 (runWord2 W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep2_good a (runWord2_good W M hk fuel _) _
    · exact hk

theorem runW2_good {Q : Prop} {e : Cont2} (he : Good2 a Q e) (W : Nat) :
    ∀ words : List Nat, Good2 a Q (runW2 e W words)
  | [] => he
  | w :: ws => by
    have h := runWord2_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW2_good he W ws) fuelW w
    exact h

end Soundness

noncomputable section

abbrev PCont := Trie → Nat → Bool → Nat → Trie

def pTok (k : PCont) (x : Nat) : PCont := fun db id mode C =>
  Bool.rec
    (Bool.rec (Bool.rec (k db id false (setBit C x)) (k db id true C) (Nat.beq x (nat_lit 0)))
      (k db (Nat.succ x) false C) (Nat.beq id (nat_lit 0)))
    (Bool.rec (k db id true C) (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0)
      (Nat.ble (nat_lit 2048) x))
    mode

def MK4 : Nat := 0x800800800800
def MK16 : Nat := 0x800800800800800800800800800800800800800800800800

def skipOK (mode : Bool) (s m w : Nat) : Bool :=
  Bool.rec false (Bool.rec false (Nat.ble (nat_lit 1) (Nat.shiftRight w s)) (Nat.beq (Nat.land w m) (nat_lit 0))) mode

def pWord (fuel w : Nat) (k : PCont) : PCont :=
  Nat.rec (motive := fun _ => Nat → PCont) (fun _ => k)
    (fun _ ih w db id mode C =>
      Bool.rec
        (Bool.rec
          (Bool.rec (pTok (ih (Nat.shiftRight w 12)) (Nat.land w 4095) db id mode C) (k db id mode C)
            (Nat.beq w (nat_lit 1)))
          (ih (Nat.shiftRight w 48) db id mode C)
          (skipOK mode 48 MK4 w))
        (ih (Nat.shiftRight w 192) db id mode C)
        (skipOK mode 192 MK16 w))
    fuel w

def pRun (words : List Nat) : PCont :=
  List.rec (motive := fun _ => PCont) (fun db _ _ _ => db) (fun w _ k => pWord fuelW w k) words

def optIn (v o : Option Nat) : Bool :=
  Option.rec true (fun c => Option.rec false (fun d => Nat.beq c d) o) v

def subT (u : Trie) : Trie → Bool :=
  Trie.rec (motive := fun _ => Trie → Bool) (fun _ => true)
    (fun v _ _ ihl ihr t => Bool.rec false (Bool.rec false (ihr t.right) (ihl t.left)) (optIn v t.root)) u

def ovl (u : Trie) : Trie → Trie :=
  Trie.rec (motive := fun _ => Trie → Trie) (fun t => t)
    (fun v _ _ ihl ihr t => .node (Option.rec t.root (fun c => some c) v) (ihl t.left) (ihr t.right)) u

def subK (u : Trie) : Cont2 := fun db _ _ _ _ => subT u db

end

theorem subT_all {P : Nat → Prop} : ∀ (u t : Trie), subT u t = true → t.All P → u.All P
  | .nil, _, _, _ => trivial
  | .node v l r, t, h, ht => by
    change Bool.rec false (Bool.rec false (subT r t.right) (subT l t.left)) (optIn v t.root) = true at h
    cases hv : optIn v t.root
    · rw [hv] at h; exact absurd h (by simp)
    · rw [hv] at h
      cases hl : subT l t.left
      · rw [hl] at h; exact absurd h (by simp)
      · rw [hl] at h
        refine ⟨fun c hc => ?_, subT_all l t.left hl ht.left, subT_all r t.right h ht.right⟩
        subst hc
        change Option.rec false (fun d => Nat.beq c d) t.root = true at hv
        cases hr : t.root with
        | none => rw [hr] at hv; exact absurd hv (by simp)
        | some d =>
          rw [hr] at hv
          rw [Nat.eq_of_beq_eq_true hv]
          exact ht.root d hr

theorem ovl_all {P : Nat → Prop} : ∀ (u t : Trie), u.All P → t.All P → (ovl u t).All P
  | .nil, _, _, ht => ht
  | .node v l r, t, ⟨hv, hl, hr⟩, ht => by
    refine ⟨fun c hc => ?_, ovl_all l t.left hl ht.left, ovl_all r t.right hr ht.right⟩
    cases v with
    | none => exact ht.root c hc
    | some c' => exact hv c hc

theorem subK_good (a : Nat → Bool) (u : Trie) : Good2 a (u.All (MaskSat a)) (subK u) :=
  fun db _ _ _ _ hdb _ h => subT_all u db h hdb

theorem seg_sound (a : Nat → Bool) {Q : Prop} {e : Cont2} (he : Good2 a Q e) (words : List Nat)
    {db : Trie} (hdb : db.All (MaskSat a)) (h : runW2 e 12 words db 0 false 0 0 = true) : Q :=
  runW2_good a he 12 words db 0 false 0 0 hdb (by simp) h

def F_3 : List (List Nat) := LinkN.enc2 4 5 (LinkN.rowFun 4 f_3) (List.range 16)

def c_Kw_3 : List Nat := [
0x116ccb0f1000656001ce80058e1d61b18aa1485d1e00058c150de8c265416e1ad09000000c484f7381c0863298680000007842c38a19d0842a9d8000001a6e6d0a0000010c800507000ca1cd000a0c9d51d8000000006db994e941400000862000002c573141281a73a0484c000001f29c9094304e34040023a000538a69bc85e8453826f4dc6ecc42c4a00e5dcb395000000000000000000000000000000000000000004ff2553f8002c39fa0000000000000000000000b08858004720019380047030536a1041e0000009230e18a7e4fb0000008e08b1a400000000000228948002da6e8000001b4e50002370013e80042e000001c98000000009bb26000001073920010b40042c000c9400000236c927c8000008d8002359f0b05c8b9064600160322642000004f700000000000000000000000010ae152bf000000000009ec000004296413d4000003c24d8a60000001798fa6c000000379e03be0000020d63d0a00000057ce3d5e80000109e134f40000000031d84a000004f30010900000071d08e79000000e3611421840001358009e21360f82863828c00000000000001de0013c0000009de00000000000000000009dc000000000013b400000000000000000006e4004ec05e0001d8000cc000000000000020f00000000000000000000000000000000019d0010740f41c04706c48800000000dc00030c0020d01a0000ea758650006dcdb0000000011a04e7180cc770b5214c6c00000000000a58008320dd8d0212c02a8da800000000000004d40b9c581b2941ba754e9714e26740000009a4248000860006500000000000000000001c43879ce1b4004180000018c8000000000023306c0001c80014505c000009cd394000009c8af2718f800083000000000c6000000000c5c3dce203a0004838600000000316000000ce08682c07d8a87f4166d0ee9dc414000cd8002343dcc28f63b68c904a3100000000000001384000000000000000000000270000000000000009be00000415000aec5eb1410537a0a184212000000008260000000000000000000000e1400313193048508001da0002b800625374c19196221e8a48480ba60800000574130cd0616201f9c2411706000cc8002be205c10740c8e05c02680000015c8d141018d87cdc3665226d800001368682b814136400147000420000006fe662082b700000057800000000004d815cad84fab50000007a8ec000001bf2079aec38000000002f000000000c345a1b220e7698630b61423c000002bc2cc941063b2574a31351e800133a3015a6066b4d59a934c000000013480000000000000000000002688000013426780000103c0026628a995030d91520000000081c00000000000000002b4000760cbb7d1b08bc59000612000eb9803ac4148c308000001599042fe0b55930760c001be00022e384101442b85f80040d6f63cd029d53a874d17000001338e940c99a458000d7000002664cb4c932a64c0b814000004c84c731e634c519e50c0000000131158c09986de800000000c14e89d0408ac1820c0000de5819962fade1bbc086ec00181407985306604bf000000000000000025f0000000000000080c000004bd6028b40010319c0000000000101400000000dd4002621d70102800055ec00be1342666c4004034c21b17faae4c00012fc020b8dd1b9b72000ab57f2032d85acad800978ab2009420002640000097700155cba5fa001ffbfe9732e0a0893000000004b7000aa97e2a9550dc5014b696a2165a25e7fadc1fe3fb4bafe9fccb3964fe00000096200000000000000004b0000fddb7afb39e000000000012bc002a72b4fd875000360654ac91554cdba574ad7ea001b6b6c6d6bea5622c4b8a9500cab95496dfa2009532a1b54a77e7299f92f9456650004a500096a524a339ca91b49149452865049f93cfc4d78560a40f86411301e0480c8e922402804009,
0x149c00000293524f38000000004c2c080049ad65e680000035800000392d61261691e229e3b0000000000058000000000000000000000000015fc0057e798000000a67967f6be85a0940000000000000000475000001488000002623a3ca8e60e01497700000052ae36aef241a0180007f00047204409435ae25203c2be00008eb84e422506419c0024b0015ec160241095e9ab0008e20000008907a276bcbc8000f1c0057825e1dd70470000001aa800000290228bbaeed50003c6000000b407d6a75d8005756a4001e28880b231d121c7000236ba24a10e1ccbb1c62ac0c524d73ae4f10809102487ec00000000000005710000000000000000000000ae0000000002eaf0c00100adf1bde112e0ec0000000000000237000000000d4d6e00037eb6adf4464b44e18f5bc0004d8003f4d446a879ad848c001c50561106f3c17803fddfbbe1bab74e222204c0a9a8140ad6d3c350971caa3dde8007780000017412c55636d6a000b700046c69ceec0056969b5a1dd000ace59c5d1548d6000003b90011a9a6469acc0023434b27e001dc1a8244599dbbb651c0d6b2c672428863328d04e3f9dabb4000b6da53497660000000000000000000000002b2000ac600000000000000005625b4b64001f9ac3196b01731600023200000000000000000000d3b480005c80055fabc6982c1717640011055d7626944a953490351d81a40824b09f4633462e4e1800519189d79c20aa318d1165ab87e06687c1c8d1da3461516000001521285c2add5aab31800000068aebaac000514d122fc5eaae638419f7aad554000000000016c2d70000016b1f63ea000002472c858eaa55348c058c6bad6860000028924011a2ea1f000002a95510000000000000000000000aa00000000000000000000a9e00000000684b54002d48b953800000156000000000015340054c00000144341000eb22d800a9752866162681526a42873831688f9f47562fd432850be0000000021e2e1d5547000ea4871f30e40019f9f27511659f33da8ca119e33b74e000004583e351541d4474ce96a1d428ae00000456a82cea2a800000000d0c54672ce19bc5300000229451001500001f02a3142278003de0029fd3e00004e27245000000003367480029ed3c000a080044d0011305b8c518830c00000a760000000000000000000000000000000014e80000000000000000000000000000000019a8003dc0000000000000000000000000000000000000000000000000000000000005398974e0b0800000000000000000029b800a6cb4e250fd0014d4005340014ce990000009129890d7474c297800a5d12696d2ca56002952d25025bc00000a534a224334666cc8003a2a4e4f400526000a0000000a4b4900000088e0013f8000000000000000000000000001118000000000000000000000291800000002228004860000000000000291521a4147c003a10000000000000000000000001478000005a34759880000000000000a3800000444000b428dacf2a00028d519000000000000000007785159c681982424827b4f61eb000000000000000000000000000000000a3000000000000000000000000000027e0800009e00043c000004430000022100000000000000000000000000007001e51723c0012000065e0007e00037e0c1d00dca2cb368a8e31f60000001543a2696619f0004ec000000000009d01c3d4231971e923b1062043f0000fcf40bea2867a89b9f3ce799968000d3448958004fa0000043e0000000018c596870000000000011f800000000405113160013e0000000021e8000008fa1e27b000000000000009e8000000a6794a78008774400050fa1c6f8000711f44e5cf2ca87486d64ac84340013c9384f08f50c9e43c686000000000000000000000000000000000000000000000000000010e465d0d2dd0e286437a16000000000000000000000000000277,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012cbf06d0fbdf700000000000000000000003ed5f000000000000000000000000000000000000000000000000000000000000000000000303bec93b81800000000000000000000024e000c0a0000000000181000000000000000000000000000000000000000000000000000005ece6a2a0000000000000000000000000003018000000000000000000000000000000000000000000000000000000000000000002a34b000000000000000000000018080049bc020000000000000000000000000000000000000000000000000000000000000004ae00000000000000000000012680060093200000000bfe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003eb9317f9f5000000000000000000012b3e992e000000000000000000000000000000000000000000000024b2554a80000000000000000000bfa002fe5fb000000000000000000000000000000000000000000004a6bdc00000000000000000017e8005f9000fa000000000002fc000000002fb80000000000000000d9c00000000000000000017dafab665ecbd6fa000000000005f3000000005f2000002f880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017c2f7be700000000000000002f70000000000000000000000000000000000004a42a00000000000000000000002f680000000000000000000000000000005880000000000000000f9a4ab657cb7b0000009297ac005eabd2000001aebd179ef31273fe560bd1321d000000000000a88b513124c444005e5542d92f22a05e8f9179de3bc4730ff19335a002f09ac2f2648ab800bc000000000bbea7c7399100000000000000000000000008a54f5de927776ee5dbbb4002ecdd8bae0000000000175aea800000002ea5d300000000000ba5746e8000b9f738005cd0000000000000000000000000f8df1363924f85f04916c4f7ee65cbb95726485c8b8f71ae2dc4b8770ae0dc0b7f6fadedbcb76000000000000000000053ad8647c8e91b232dd3de91722a4488e91121d795b990d6e178a9c53600000000000000000f290b21241c824a272cd5a9a5e0a6640aef900d8000000000000003dd7b8f6ded2ee5db6dd765b6b6b6d1afdb301d6c83047f096030c81781c04940ba2844e2780a00d1596c57580b00b6c2d7dae000002d6dacb576a800000b52108010065d4001ec811002010002980d004001807000398815a800169c00000000000005a600000000000000002d280000000000000001690000000000000000000168c0000000000000000b440000000000000000000b4200000000000000005a00000000000000167ecf0000000000059db38000000000000000059b00000000000000002cd00000000000599b30000000000000000059700000000000b2d65400000000002ca47eb2764ac8d90b1ea5c00000b1c00000000b1b631ec0000000000000000162ec5589000002c4000000000000006bc000003d70000000047d6bb1f000000000000000000000014b0000011ec00000000f591329500000174800000001741ca000d70000005ce941730000006a8000007aa000000005ca93c0047a000001ea3d3b0e00000000b0c000005857a51e400000000f44000007a0b92c2000000001ad80000160de7c7800000000477000001ad294b0400000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_S0 : List Nat := [
0x100600f49d0020008de3d13cf3d53e23dc4a0ce057f3c93561c700047e48248448c1f10a74f685536048e48d48c48b4d34d400104100043b45894a0740723004d58555b93dd48a48948804100094a0743001bb4d480e3773764073750260091004d200043b4580740721be1bc1ba4d380e4d54d44d34d20001be1bc1ba59c4d283d3dc3db3da3d94b05a400f0023813104114e00160005c85c25c65d01f14e0d4f4f600803d10d2ed2ec4b036b01854a1145a55a300600f5a40020008de3ea3e23e03dc14c4b083d1df4281f254a00810d2eb3f536a00600f0008de3e23dc00828a14954a83d1df1de1e01f24592f90080181c01941580003e03dc00614e29200814c28a5255a58180e919415836c34033f3a90003e23e03dc14e0095a483d38c41f3355a55a40003dc0062923cf5120084a0c9d4a000014e51349d81136f3fb3fa25c11f0073494be5a200300000091442240503e5a8da605f41e31412f29657347d0000e12295a68c71b71b61b50361b401e07e2251c924e3cc2280e824c58e59959859647d5643f058000072f3cf4054480e05a7d365e60ed35b5970009144224050e12295a6da253600042291440503e4155369ae3e23e15222ea0000aa32c32e3303323341f53e29124c012715c1451340f31c515551d0004044710aa1f00a54c095549e1d831019b12f47d0003ce3e10e122d1f149f9113561ad18529435e5980000e15c70a422d49e8082443350000080066565123cf33581849f49e49d00014e14c51349d8082863351e038c03d5a55a44ea15f00f1011a92945985960003cf00600828a0e12274ea8083a83351df4210003cf0060083dc28f5a58083a83351de4200003cf0060083dc28d5a48185b65b55b40020008de14c00828b5a38510f148448348248101000091403e1855a281136f2fe2ad25f11f1a20073494be00300000091440541542203e1845368c71b71b61b51b408507e2251c924e3cc2280e824c58e59959859647d5643f058000072f3cf43b2280e04c1d363622ea0000aa6f91f54c080e5e11cb1fd1921ac0001be2f62f82fa2fc1bc2fe0754bf8114c14c04bf4be0001861845664be86b0112471781911560072da2881191991270005b55c55d203c1866ab68c1842c02c22c41f35a186b0112471781911560072882c005159f59e58f2da4ff1191992b72b51b112711253612401600c0ab00300001053221a2c82c721915c1451340f351d0000aa5b56f95b75bb5bf5c55d28df5a09410114601911560072881ca39000300000091418440540f03a2c02c22c559f9400113431560072881aa29838f00300000091418440540b03a2c02c359e9f508400701128829948047f32200300000091418440540703a2c158f8514ff3963953940002ca2c86aa4ff9ae3e23e12192c72c821a5222ea0000aa6f93341f5536be21ae1121240161770df0042ea52251d0000aa1e81ea1ec1ee32c32e33033291553291215c1451340f31551113575310160df00418f00a51d35e0004710aa48e94b5319ae2401ec1eb1ea00b17712400400a52200094b716531bf029d5dd4925dc5db5da5d95de58f5642ea0003703f0dab2ea00033b522daa2ea0001f751dda92ea0000a935e8c71b313012511012f0e82e62e44484473f052251d53647e04a5b105f0045b200d00a5b335e2ea58e47d58059759658f0009812ea8c71dc12511012f0e82e73cf5d153252235e00d05f04a00400a2ea53651d58e47d5805985935640009813675228c71db11012f0e82e73595d05ce53151d35e00d05f04a00400a2ea53658e47d58059859156400098136551d92f2090e80c73d52925cf5cd5cc53644335e00d05f04a00400a2ea47d58058e599590564000981363536da65730004c4573da55730004c259dda45730004c059cda35730004be59bda25730004bc59ada15730004ba599da05730004b8598d9f5730004b7597d9d5730004b4596d9b5730004b3595d9a5730004b1594d995730004af593d975730004ad592d965730004ab591d945730004a9590c7d5730004a747ddaf56400037358fdae56400022f58edad5640000df580da75640007aa573d8f58e44d59010118c59100406756459200a3d857347d2ea5a85805b05ac59359559859c59e0009b7564,
0x10180af0b00a70cd0020160004890a71f133714c0032c818403917d4d1da25e00009142c81854d0bfc0110151911ab1781560074af09426c16c1b92350c01283230030000009143d03da3e03ce40440640840c4144172c94af8112ff06b2aa2a908421f12b3ad2d61630001863e040640840c41441769e03b4af81825b2a411333c1ee0003d03da14e14c0054ae91101707c08c05c0bb13435e0004704744831eb47b87800946811737900e46d0304d23ee1cc2a249c00500100094a43e44044d44f4591f41eb33847480909b0b90b114200007244044f0741b346d80e40a4090001be1ba1b61b81bc58746381825b22a19333c1a008913605125001116b16c0923912a932407b0cc08218d2d62d701a0380f70000105a200000514e91414c03b5ee5f05f603e229441a5005101116b16c0921363912a932407b0cc08218d2d62d701a0380f70c70a10000105a258e00091422c03b5ee5f05f622422022221e03e22a3d541d91238037f51d0001f21f41e81ee1f05c24128113741911ab1781561a60001864193e32c02c42c62c203f40d9874ff0002ca3ed6aa40480e0b111756d2dd0001be1ba44c44e1b81bc1b60753dacd14f61113da40d17e2634530aa54b10e1f25400083a80ac17c00414a1a918529419c2951dd3d71ad0c720a33538c00f49d5a63a91dc1b32091db12f4244f31de26b4f44f52be1131933f22f93f41144ae1ce4af3d93f70182ec3bd2eb3200060e535e58e47d59d5995985960000e100814e28d1bb3a88113fe16a08405b4043431a11f51c24635a841215e1194742241684411390ee46d1c33da0092072b51b15670264c01125100f91d815c1451340f33555763531c61c515500000519b31624d23235a26947914a1a941d47b26a29629e4b01ad29d0c720a5a61dc1b32091db12f3a900a17c11626251d56458e47d57359a5965955925900000e19143ce1bb59d3dd3e63d558658e5950a53da8112a705b04f4054041f51c23475624635a84df41215e31211957e4742244721685174411391bf0ee56f46d1c32de3da0091b134a0261121e40f915c1451340f32231c64c01c51551114d117e2634d040d49f1d01161d72d328454154e54c1c01ee3a845a00000519b31624d14a1a919c29541d47b4ed58826a29629e4b01ad29d0c720a5a61dc1b32091db12f3a900a17c51d35e56458e47d57359c59a5995965900000e19143ce65e66566666b66d66e51551a52252552a52d1bb59d0053a8bc23da27d0ee3ca3571b835d26a29629e4b01ad29d3a900a14456457359b0000e191422d1bb57e59d3dd3e61f058658e0a74d1be23624913e03df4902ea0000aa1f54b09112233ca1e427d35e0004734880aa45343c3393dc91241438037f1fc1c718214818111149e4c014d07419b12f14a1a91b835d1ad51d35e59b59647d0000e122d1f04536d56c23013db8113001020cd06b2aa2d82475585a82ba19940f1271125772491fc14811149e1c52ca0f929e2b93834103823da27810f3bf34c0260094d43a900000500a29d19b12f3873d014a1a923335b1852941b835d1ad10051d35e59b59859759659347d5640000e191422d1bb57e59d3dd3e61f058658e4580743daa9e3e221c51432d44043f43e4712e22e011128f35e00022a94a36e47e4814820aa3dd44a5c43da8085505510000080066755313ec3d983d3dc3db3da3d900f0000088de14d3bd83d3dc3db3da3d94b04d11d71d61165702de1f91c300902617c3353a938c49d00f0020060134d329c4d50013bd5e700d4f04ef41c41938b4184e64e24e141512f24d4763d01a935b2942953d729657359d59959859759659359159047d0000e122b3a98092de3b51d71cf3401ef0e911301836c4214203bd00201300043d43f44344844b44c44e0741bb0093a98093bf1c317e1163aa3a936d36c3bd00044844b0741bb00914d36c8091f934c1d626333f3a519436900044344c0740721bb00914b4218091f94671d62b033f33615825900043f44c0740721bb00914942081836d25a22a1133aa33a3391ef33530f4d82b41d828f3c73531551114f61d949d35e00047147747b47e48148248448c5b70aa00614e6561f141f83d38c42142041f00029265738c81822a15936c1133393403a91ef4a0,
0x107336335e0003dc33447f0a61f14fc8071523ad1332aa00003c40c03e4171813ad8070af1630cd08400003c41d40603e17d48e88a05128b2501ca1aa2990070110c537337237100301001536f3fc0000009144134043dc55648d80e0ce1150e001f0b90950dc00946d48b48c02532804e00500100a0003d09143dc43a43c44244444045344f44930141248c81122c3733723714643ae00711f36f5a240e3021794631cf2031fd1742db03413e00300000100a0003d091443a43c4424534122fa07548c8581062d03853cd3f05900000db2270a71f15ed38585529c36048e48d48c48b04100094a0741bd48ba2349e3160c72a11691301251103a95a624d58e5900005c76fa36236436636836a0e14f5b502c60094d40051f900094a1bb59141744c0744f481836a1140b716100014e3e13dd14a14c0094f09611145a30184913e60b00a700200003f1848de2c83e117d4a083d5eb5e85ea0180b00a715600200f0008de14c28a03f1842c817d4918111ab1911781560d120e23832611b2372c10001863e33e13dd03f1842c947eb483494be3fc0000673b30004226ab40441a97c3e24d314c29c4d500500100094a43b4044583ce074416bda10401f18022f2dd3be2480001be44c45844844e4223ec0753dabfc4d006718c0004041853fc80701534936f4be00006718c0004044220381843498073480153494ff36f4be00c0ab00042240403c1862ca8df333da41161d71c32de00928c4d314c29c3324d533333538c49d00f00200600500100094a44844e44c43b4584224043cf8de332bda10401f22f1312dd3be2480001be44844e44c4584220090753339f90091d628c4d314c29c4d500500100094a44c43b4584043e1074332ca041a41638547e5280c74f44f024d35a2955a611033112533213033316958e59959259000022a73c3680e122c331ca004a41a15f4163854f40c71ad1691301251105a62951a935a24d0e824c2cf08c3313323332e458e59959659259058047d3f000022a73c3685b40ab49080946602600007257e6c207443b3e2be25e43624913e03df49029e2ea00022a94a33836e29e8c720a1691301251105a612f33133233358e47d00022a73c36822c3ce0e14f48c703906431a3183173152e824f2e329329158e59859759359159000022a41622c7403e00dd4f38c72a11691301251105a633133233358e00022a73c36822c36a0e14f08c703931a0c93183173152e824f3d12e329329158e59859759459359159000022a41622c7403d90dd4efc6d01d03547a3ce0e83a95995925800000720da1b374207422b4edaed03d01805d25942311305e4504511ee00200f5a33bd0008de3d23d03de0080054e68181ce1941580aa1f300014e3e114c3e70034e281106b2aa2a908412b3ad2d61634e13fc4df0bc04b1970b30b22060a502407605807207c11103303f02f1ae1183613de3fb3343d602e0750d82d22e82432e63a13d34453cf3a03592d02922cf24c0e81c90193a907811700035e5222ea3f047d58059859059159359559759b0001bc1b522b06f0aa91433233032e32c1f34e1bfc3350150e70f100649d00238c00f00c0009144042c91853fcad13d404603601b02508004e0c525405b0110cd1331320af15200701536f0030000b20722cf24c0bc0a503f3343d60e81c90190781173a902e0750d83f059659b58059847d0001bc1b522b06f9141f34173390a703a1844e1a500510114fc0cd20f20e1331321720af09415200732401536f4d000300001000091441740840440640c41441d2c84df8510613923242350403442d72460002ca40840640c4142c803b3249ae3613de1123fa53213a1bd02f0e20fa1b202112e1670870580860720a402311101714818147b4b05222ea51d35e00044c47047247447847c4804834890aa5c63fb8510613923242350403442d72464d801536f4d04af0084ae3bd0120db09921b27a14e13849d1ae00200610531006210648f0160fa0e21bd13a0000105222ea0004890aa5c60a75c070b5b46f85b66fa6fc7007083389141f13fa81136f3fb3fa25c00018618454936f8512502990114d120f20e1331320941520070030000104d00004890a79141f133741714c0032c803a03e4d88810aa0a51ce13b,
0x12fe2f82fa2fc06e1bc48081129948047f3fc00006718c00040417c2c147f81114114006b16f1f613d0072460d913609111a01536f00006718c3fc0004043d13d53d93df40640a40e41417c2c94dc81106b13313213d15200724609111a44e11831601536f00006718c3fc0b30ad0cf04b11207d0f40444444770a11a019314603c4464780c91f01ff08e0242432e50b405e05d03d31f3ab0902250e95a32be2d306535c1ce0183bd01224438c49d38d42200200f04a3f059759b59951d5945920004042273d10050db1f00a75b61f45c731685106123620d23504015118d24600744301001536f00006718c3fc00040440640a40e41417c4172c844e85125029901120f20e13313209415201001536f00006718c3fc00040417c4172c8039443b8d03d44e2ed2ec2a35a33bd01224438c00f49d0020008de3d100514b38d83d38d42244e2eb3685a33bd01224438c00f49d0020008de3d1005149422c9405111a20f20e1620940071630b311811207d0242432e50b405e05d03d2be31f2d33ab1ce0e901008435f01536f00006718c3fc5a33bd01224438c00f49d00204a09022506535c05c04708e51d3f059759b59900040417d0052273d10db1f01f40a75c75b6147316d2733115f2a15d20c73161b31dc1db1101a924d12f44351c56458e59659047d3f000022822a4720e124dc8e01c03a0c708f0193cd35c1c90e85144ad4ac3db22829258e59059b5985805643f000003c03e17d3d144c7310e031a85548748604100094a2f62fc3002fe1b931881820019415833b1f30003db3e114e14c00331786211208e07d0230580241114dc17604753e4c319d03323e1e702f2ca47b29e2d20fc2e80d40390742cf24c2d02923a03593a13d32432e628c14c01e56839906c28e21501a0c706d3182e322812f35831a24f3172933152913d251d35e3f059859558e59059159756447d59300094a22a30106f0dd3db41631591215d36329f08c1110a414818103351d35e00047043a4831ea70a3303341f25c653e9110a408c11812703335e00047040441648370a1f34c396a0110e32ef16c0005a200091417c03e0394101822c548a83d2ed2ec01845342406e0710085a33bd4e60120e01034c31950f21d12621d00dc0434682200960950b912100902504e53d08000600f49d00200507a2912bb2930353ce0483d102d3d204d24f4d448908535800a00401347d5975955945925915900001bb3391f322b0a70dd412468b1d03d5452eb2a400f5a33bd0008de3da00800329014945383d38e4245444531ff1930002923d43d828a00329014742497c33503413100649d00238c00f0130001bb43a07548985504e21102516504148848948a3dd00a0040131d00001bb43c4124493d106f488ad13d404603601b3f059600033922b0a70dd5c244853d85126c23620d11a1a416f1f616235f1b00980920840100009143d140640a40e03e03941617d52cc055610110073ad48e5a20d306b00300000091441441741d41f40640c03a55840583d5a338d4224f11cd01253e53d3a300f49d0020008de3d10034f1a4306a2e501404d3f059700033922b0db0a55c544b52b9123eb49c60560651d00094a1bb1f03381f21f449c8dc04e0e048d06718c0000714494041bb3015563dc52a9ae1e61e509901413a02b0211115171762d22e752235e3f05980004800db44b1f041532c5c744741147c33452883e0831ae0d03611120560e20fa06311c0280330660312d12e444a3d505c0474b01762d22e75222ea51d3f05985995960000db1f032c5c744741147c3340a55178e824f24e31a1b45805975960000e02255148e81c92e31b63185805985930000e02234ad8e81c92931b53175805985910000e02214ac8e82252911b73155805995900000e021f3db8c71b33db1301251103a95a612f36a52c52b52a58e47d0001f02263016c24156d50dc45344b73f36b8c704d0321b71b61b51b42e52251c924e0e822858e5975995985965805643f00002264150dc44b73f0e036a81836b36a2f900014e14c5202f981836b2f925910d45000810e3f43bd01242c18623449d0021015460003dc68c69069d2c94508184ad4ac3f400014e14c5233f48e824e2a10a95805960003dc36a0dc227510866111,
0x18c702e06c3d62e30e847c2283db4ac4ad51400040d0e022645274658a8112014b500018618417c17e54b4b59110870592d03343cd47c0e82910000e00aa7106fb5ed5898c75865841902283db4ac4ad5140003348de1f00e01841ba2fe2c82265889fc1111b81c60c724d20a1b31dc1db2093a95a635d12f0003ce5b60aa5cd0e1564b3538c49d43900f0020063630161122a029f2f31265e33e300007532e33033233632c0086f90ab3f0a283f05640000e022d228a9d56400036f22d29dc9256400036b22d492dd856400036d22b587dd756400036b22b586dd656400036922b585dd556400036b229584dd4564000369229583dd35640000e022736b3e1be12ea0003371f52eab622ea0003351f5362be02ea0003311f53e0bdf2ea00032f1f53dfb612ea0000aa1f3337361bde2ea0003351f33dedcb2ea0003331f3582dca2ea0003311f3581dc92ea00032f1f3580dc82ea00032d1f357fc8f2ea0000aa1f133548fdc72ea0003331f157edc62ea0003311f1577dc52ea00032f1f1576dc42ea00032d1f1573dc32ea0000aa3331ef570dc22ea0003311ef56fdc12ea00032f1ef56ddc02ea00032d1ef568dbf2ea0000aa3311ed567dbe2ea00032f1ed562dbd2ea00032d1ed561dbc2ea0000aa1eb32f558dbb2ea00032d1eb551dba2ea0000aa32d1e9550a965730006090e1296d8d5730000dd74c60854fd8c57300074c0db54ed8b5730006080db54dbd759d0006070e13d7d8a59d00074a0db54cd8959d0006060db54bd8759c0000dd74860454ab5d59b0006030e135dbd659b0007460dd6023d6c7c59b0007460db47cb5c59b0006020db35ca955990005ff0e1295c7a5990000dd7425fe47abd55990007420db3d5a255990005fe0db225a945980005fd0e1294ae85980000dd7405fc2e8ae75980007400db2e79c95980005fc0db1c9b5b5970005fa0e135bae65970000dd73f2e6a4f5970000dd5fb24fae559700073f0db5fb2e59a95960005f90e11a9bd45960000dd73c5f83d4ae459600073c0db2e4a4e5960005f80db24ec795950005f60e1479bd35950000dd73b3d3bd25950000dd5f73d2d865950005f70db73b546d855940005f40e1545d845940000dd73953cbd15940000dd5f53d1c785940005f57390db478bd05930005f20e13d0bcf5930000dd7373cfae35930000dd5f32e3d835930005f30db73753bb5a5920005f00e135ad825920000dd73553abce5920000dd5f13cec775920005f17350db477c765910005ee0e1476b595910000dd733359a935910000dd5ef293d815910005ef0db73347da925900000dd731292a915900000dd5ed291bcd5900005ed7310db3cd92f47d0005ea0e112fa4c47d0000dd72f24cb5847d0000dd5eb358bcc47d0005eb72f0db3ccd3c3f000074c48f539d3b3f000048e74d538d3a3f000048c74b535d393f000048a749530b343f0000488747334d383f0000742485529c4a3f000048474344ad353f0000740483526ad23f00004827412d2a433f000073e481243d303f000048073f522d293f000073c47f51dad13f000047e73d2d1ba13f000073a47d3a1d263f000047c73b51ac463f000073847b446c453f0000736479445c443f0000734477444ba03f00007324753a0ad03f00007304732d0acf3f000072e4712cfd1a3f000047072f35e9ae52200033232e32c3303343383361ae8c758e00021e22422022c22822222a2260c791251d0001f41ea1ec1f01ee1e81f21128e85800000e00da0dc0e891135e0000a60aa0a41118e82e62e42432d106a06607d0635805975963f00007090e00a51ef5448e847c2923342d00490c658059b5903f00006fb0e05b75cc0a55419121261573e351d00007532c0091ea1ec1ee1f20ab5408c703208524f3580e85144ad4ac3db22858e59747d5805643f000043b4152260da0e053e8c72281b70191b61b50201a91b42251c924e58e5643f059659959800041244c2260db527a8426b3f403d5a33f642a42901254d45b24449d00238c00f0008de3df3e600551c93e30429c48012d05a4314302112390ca1bc39a39827100094a3d140640a40e41443c44044444a41c4531ba30129c80e02c1150ce0bf0430950b91210094bf00500100094a43c44044444a1ba2f6,
0x107e38738c00f0a91a924e49d00200604a2d12e45230003db4110db47c2273d00aa0a54f091102852305644a3d50000db2270aa1e952391102406607d06300047f4800aa1ef3ab83d2be31f2d33ab1ce0e90182ec2eb00f5a30084e23bd0020060008de3e13e33e70082902ed83d2ed2ec00f5a33bd0008de00829014b2ec93503d5472eb15800f5a33bd0008de3e10080052901492eba9925a22a1f01a00c90a108f4784773cd4464442d003c0440581070eb08e0084e23bd06535c0641c901207e38738c00f0a91a924e49d00200604a0000db2270a71e9523c7605606309704603b01b1a80fe22e15b2d12e444a3d51470003db4110db3395c01f40a70751b54dbc761080630a504603f01b1740fe2051432d12e433447c1470003db4110db3395c01f40a70751b74dad8d1921e31e20001be1ba0751b21bc2fc6e036380e11614315b2211881c205b01149147e2ac16b16a1a15a841a1d422d2783bc10f00910051b0e648b2b81981262ea1125180ef0d536329f2f31110234db4da2d12e453854e3a152500040401000500100a0040003db4110db73a2288de3dd3e13e33ed14c28a45832e3303340a45c12eacd20ac0003ed1be1bc59c51b8073ac11f00003c68c03e54840551a8514f72c039038f3220002ca3ce68d4f7da841a1191fe0009146ab0ab5d21f35188c701a06d1b41b51b61c91b72252281a924e0000db3db41122a5f6511c761b20003db4111f41e81ea1ee5c047688d59000e4f00e107721427506900913f40c0f21d31d20013d856a0004463db9148de3d03e13e741106e58a4f0a990a70b03650110553e92532f636629a04100046700200094a9148de3d03e13e71bc0742f82fa3002fe1b34f08f200e4e70b110411748b01f10b09b0780fe02902503b02f01b03703303144a2d22d13d52e72e44e800103e00094a3db4110a547c70433906f4e883703b44a46d4ed00e0f21d31d201f4e748b10b0fe02902558b0353ce0c70e85143db22801a06d4793893882a14b100500127f51a00094a3db4110a547c70433906f0da4e8a9b5900554d40e10772142750e422d04148b00094a3db41106f4460742fc58b4e791257f57305c0470005c71f41ee1e832d4e391258257e05c0470005c71f41ee1e83334b28c72a11301255a60e826938a3d24e84e752352451a00047c36a0da4465f72a1bd20e802d3a929e03e13c00094a73a7040da4474b19ae0bd19d03e0834763a154646f4b00560fb04705c0e20fa0ef06311c02803701703306603144a2d22d13d52e72e40003db4114470a50db46f9120620d00003db4111ee1ea1ec1e81f45c04768c702d01a06d1b41b51b61c91b72252281a924e0003db4114470db5f646f81836836e1141af15034116100014e3d03e13e70094678084ae4e23bd0060020008de3d03e13e73da0083f7cf03e62990b00a701125008916c1b92ac16416b16a0cc07b0020000040008de3dd3e13e73d003b3db4103d08181131ee0084e23bd0060020008de3e13e73d014a14800829985125029901000091403e2c22c42c81832508184b24b13f700014e14c5303b5bf80452f90a20b754d3350e820a35849d0000e03dd00614e6562275eb387d182a120a0c735e3871c546f0f92ca02634c37546300e4672af3033b51e422324d1b31dc1db2095a63d012f00113902501f48b0fe02900b00006f3390a522a4490e134c95e4120f341f2241551dd19c18523314a26823219b0c738c15f04e00f0020060e04d401335a5451a935b2942953d72091db1dc1b312f30b4b05741c624d5a600094a0a522a7076d158d0740e11bb46781825925a11333633a36c1ef33538c49d00f0020061cf2b017c01340b46356934c46702621c5112ca43b0f948b2e157846f5751c534a2032af2332683874e319b3b53311e451b2232d024d5a635b5453d047612f0e82e42d103101b00100b00006f3390a522a0dc44836c8e858b3a92e42d103101b0004483390a522b58b8555b848500e31800104158e00094a1ba2fe1bc3001b21b40742fc59080e2f15b700100094a1ba1bc1b21b42f758e80e1cb1fd0001be1ba1bc2fa2fc1b21b407558d80e01f1150291540001be4444491ba1bc1b21b46cd06f58cad10313d401b0360000a53390dd22b44858b,
0x14dd1013a73da0100002072ba31218215e1195321bf1be41238037f13924b1fc4733c94f62e21c72e057a0ee2401ea14818111145849e03e5791e61e500100b4b024d26947914a1a918529419c2951b835d1dd0c720a1300c43a95a61250c31690b61100c23d70e824c2cf54e5380003390aa48e47170437f80e1041172041d422d2dd13f0094ea22f10000500104100094a44645844c4223da3ed40643d59d5118552712772181e31e22173b610f0003024583ed40643d59d06f4ea9283464ff34941a3fc0004224112ca3da4044ddcd30f93da18024940412741a5a84ea22f4dd00500100b0000100003394714460a74584481f344c44e9144224124184113db3da81105b04f2ac16b16a1c23471a10004124184111863db03f4eacd23dd48b24800100094a4464584113db59c4ddcea5a33bd00620a5e504a12f0000e122720ad3129e1ad26a19b29d12f29600022a0e133822d29d9113571ad26a2960007170a40e122d458d465110003db41122a73b0db2a1d4d2a102701a4f027f3a10003db41122a42244673a27f83d2bf3213203d93b50ac5a33bd3621313dd00f00200601300022a73a3db41194a4463391bb362ce70090053dd0960f20003db41194a4461bb0743dd83d1df1de20c1f228300810d1160fe01b04606347645801c3cd2d01470870230521113624b013e0f03f021a2192f91cf0500705a33bd4dd0304891312d12e453854e2a101a4f027f3a11e51e60bd1e700600200f01300022a73a3db41194a4463391bb59d07536281106b14114012b0930820071a510a44e36a24302101412217e51c1d70420381a847847745803b4464440a509703c0441080561070eb5a63d201a0391c902222544a3d533447c0133df1800414b048e0fd4be3fc01e3cc2cf0861110f005003053854e3f013121921a1e61e50bd07048900002754d03a35c00305f00022a3db41194a2290db3397041bb59d0752265c04061e945880851c10e0063f43bd0020008de0083e63df51c8c75143db22806d4793893882a12ea3a127f00022a73a3db4114462284f09a803b1d70974dd05601e4763cc0632cf14704608602311103144a2d13d52e42a101a3a127f4b03f021921a0704891e61e50bd1e701b0fe11610d0084f10062f93bd13100201300073a3db4114463391bb07559d3d12294dd88d00e5900bf1210520c62d03cd0b301c4da1900f21d31d20e107709606948b0090304e80501ae3610831124760a005623f0fb04705c0e20fa11c0f002803701703303146f1114dd2d12e42d22e744a3d553854e27f02222500300500100a4b03623a10fd4be3fc00005f02754d0003db4110db73a2290aa8de3d13e259d4041ee4dda5001123614120d14015109318d0820074434da48e04203801c4784773cd4464442d003c0440581070eb08e47614702303a35c0391c90222250030fd4be3fc00005f02754d0003db4110db47c2291f43d13e24041ee0a74dda9e03e13c00073a22a94a7044474db8071a524610a11a00041903c3d13e203e4062c94da80e2652b31d422d1741a84db4da13f00910f3c303e03f03b29e28154e0050010003db4110db22a41994a1f43e76e159d0a77045c070d711458458a664d20ac0004231be3ed59c3e08552772782181e31e22170004233023ed6e03dfa0001845838d42220c0082ed3bd01207e38738c49d4f100f0020064f00650900640a904a1c922535c1a924e0003db4110db47c0aa22736281838d4224f02ea20045820c2ed0084e25a33bd01207e38738c49d00f0020060a20650900640a904a0c735c54d1b41b51b61c91b72252281a924e3a10003db4110db73a22a2282eaaea19a3623e03df1125182082300493134dd41324a0d53cb33447c53854e3a14040100040003db4110db73a2288de3dd3e13e33e73ed14c28a0ab2eac761470231114f05233ab4b02d12e42432e50b405e05d2ed0902250084e23bd06535c0641c901207e38738c00f0a91a924e49d00200604a0003db4110db47c2273d00aa4f0da841a2661794d21160300fe0090964f04e801b0501ae0bd19d0834764e305c0e20fa11c0f001703303146f2d22e753854e4040100a254d00500100a0044b03ab2432e50b405e05d2ed0902250084e23bd06535c0641c9012,
0x12d119c58b0313fc0060023bd0e75a20040ab01b0003393680da4701854480a51859120b218407224b3fc3d93b53bd0020e75a20040060ab3a80001f448e4701851ee1e81ea1ec0a71b88c70a901e3d43580e85144ad4ac3db2281852d158b03101b0003393680da4704054483dc0a519c99b33112f00036847022a73c0e1185d1b1790302d813922415e1c240107106e2ba0084ae3bd4064bb3fe2a72ac0e701106b08416b16a3b42474603431f51a15361191992072b72b51b11124c041f38c00000f00200653250e50d5a015c1451340f330016828f1c53552233c73531c61554580ee1b839e32c37f1dd19c18523314a2692682320c713012520a16911024d3a95a63d729529435b1a947954535a0e824c2cf00100b4b00c20c30c40b654e5380003390aa48e47114aad800900500094a06e9141854134480742d880e3ea4d418814315b17d2dc1c300148b00094a9141854130740714482d88182ec45342400200f5a33bd0008de0083da3d43d80032902bab324160f92491273335a82ba0100000671bf1be4121393b34734f62e21c72e014818134711149e34a2d82dd00b4b023235a26854526947914a1a923335b18529419c2951b835d1dd0c720a1300c43a95a61250c31690b61100c23d70e824c2cf54e53832c39e1e737f0003390aa48e4714581b881106b08416b16a2471f51a15a82783c30093001991b12071124c041f38c00f0020060130004d54d35320f915c1451340f328f1c53551c61550050014b024c2cf24d5a63a91eb1ec05048b00b0003390aa4710e147747b47d47e48148248448c32c3324581840740a534ab4c36c3a90003390dc0e10a506f300b8c41f00f00200601611220715c1451340f33551c615534740c22f3da3002d81d31d234f2484b024d23235a26854526947914a1a923335b18529419c2951b835d1dd0c720a1300c43a95a61250c31690b61100c23d70e824c2cf54e2dd1e737f5380003390aa48e4714580752d891941224b4f61c714818111149e4b014a1a918529419c2951dd0c720a1300c43a95a61250c31690b61100c25383d70000aa48e0e14230a43479112e12e021c13956b3be02c01f0003390aa47e4810751b930091124b15511912741a51a2d83004f740436f19501000000328d00448918001324d23235a26854514a1a923335b19c2951b80c720a1300c43a95a61250c31690b61100c235d0e824c2cf54e5380000aa48e47118407559d1bb2d8c124f61c714818111149e1552ff4b014a1a918529419c2951dd3d70000aa4710e122d3ce1f23009121d815c1451340f30001f43ce1f25b52ffda159f59e58f2b72b51b128f3c73531c61112ba0b20f60030fd4be3ac01536f0000000aa47347747b47e4814844881849146ab68c03f1f32d88111020ea04f05b2d83471c22ba31215e1fc3c91c700047e48448818418603f1f30a72ba9b14123c41c71111481812234f51e434a1f51d02a73f72ff49f2dd0f23da3dc1d31d234f17938025d0e72455a20043fc0ab4b024d49214a1a91852941b80c720a1300c43a95a61250c31690b61100c235d0e824c2cf54e0003390aa74c4714474581852dd9122ba15c1451340f357c1551113ca27d2d83c23001444b05a20040ab0003390aa4714881850751bb1f03e62ff9121821d815c1451340f33c81551112e21be3b12dd2ff17f4b025d2455a20040ab3fc0003390aa4714821850751bb3e02dd8bf34a00e3da00100b0003390aa4734880751bc1b41b61b81ba3da94d2103ea1cb3fc1795a20040ab0001850751b93dc8a800e3c22033dc13e00100b0003390aa4734880751bc1b41b61ba43c3da9e43c44ea1b11f52a73f73002ff2d83b12ba1824121fc4f61c714818111149e1c50f94d32042ac1a12150552772181e31e22173bc28e10f00948b0050010414b024d5a63a914a1a918529419c2951b835d1dd3d710038000b3d93a83b53bd0020060e75a20040ab0003390aa4710e122d44745818507438083d2bf32132000f5a33bd0e75a20040ab0001856743a883d2bf3213d93a851b4d248b24800100600f5a33b53bd0e75a20040020ab00094a0e145818559c380c8b51b2485111e43c41b11f52a73f72ff0e740630001105b04f16b16a1c22d83473b13b41a15a8,
0x153a44653c2432e60fd30101e3580e81c614a0b60c40c30c254e5383fc51b48b1b800100b3d93b53bd0020e75a20040060ab3a80003390aa48e1850a51b8bf70650643d62e83342d205903303f02f0750780d81170e75a20040ab06d3d208f2910003390dd1850a506f2271b530a9120b21841da2312081751680700ee1201000003391f448e4704053ed59d0a51e86c30713098180e91941580cb1f309006400847a2e810d44a2d225e0370330c70b803b02f04c04e09b0781230250093000d71044c80052283db4ac4ad51454f2f901e3580e81c60c40c30c23fc18554e0b65381372dd2ac08e26914a4b048b1b800100b0fd3013d93b53bd0020e70063a85a20040ab0003390aa48e1850a51b73009120b21841da2081dd17516818b0700ee3ba12010054e53825d24551b3d93b53bd0020e75a20040060ab3a814d2dd2ac08e26914a4b048b1b800100b3fc0003390aa48e1850a558707130080e3ea5fd3e94970040ab0001be1851bc1ba3002dd9120b21841da2312081751680700ee1201000092a714d4d40053fc51b48b00100b3d93b53bd0020e75a20040060ab3a818554e0b65380003391f448e4701850740a51e81bb2ac8b825e04e2330250264d417c25d2455a20040ab3fc00094a1850744491bb06f2a780912012314d1374d42ac0b825e2a71121842301681e61e50ee1e708504d04804c02d0c72690521bd0c630b30a30900500b4b02283db4ac4ad5143d13d224f54f2d02920fd3013d93b53bd0020e70063a85a20040ab01e3580e81c60c40c30c23fc1b811c13918514a54e0b65380003390aa48e1850a55b726980e3e949701f04e0290254e10092950050010040ab48b00094a0aa18507444933232c43c22b44644a32e3301f34121ba2acb3405958a03f29400929528a45f2ab4ba2824552bd42603d1df1de1f200823310d0050013fc00600f5a32f93bd0e75a20040020ab48b00b0003390e01850740a544943c22644644444a43a3dc2a780e02c0bf1d31d20431210960001be1bc43c44644a1ba07129580e02c0bf1d31d20431210960092942334b106801407008309c06a1750d00cf04b0b211203f1080590493343d606526907106e2ba0d328a45e0081642602ab3fd1d94ae2fd0b40c90a108f06d0050012913ce3d13d224f44653c3a13d32432e63fc0060023bd0e75a20040ab48b00b30930a30b0520c62d02920003391f40da4700dd1850740a54495b72272698d258c5900d80a806f10b07502500148b00094a07444940f3dc4534441ba06f29485507739c21623b06f10b0e412c0d402500909626801f24d23346d4b107f0140700830ba06a1750d00ad04b0b211205603b02803744a47a09002f0cb0331592d20182e82fa1ce0640aa3f700500104144453a3a13d32432e648b00b30930a30b1d907106e2ba0c93d10a13ce0084ae08f2910023bd06d3d20060003391f40da4700dd8de4050080740a54495b722741140b4153e726980e1d31d20001be1bc1b21ba1b858a26884302c00900e02914315b00500148b00094a07444944a1b21ba58c24d80912002914d0e04d400500094a4050744493dc43a1bb2339cf00e13e14315b17d0520fe54118511105810808e1b83ab2d13d40a907106e2ba0084ae0c90a108f06d0c704c03051b1793dc00100b2283db4ac4ad5142913ce3d13d254f2d02922432e63d93b53bd0020e75a20040060ab3a801e3580e81c614a0b60c40c30c254e5383fc0003390aa48e1850751b88c719b13012520a1691103a95a612f0003623643663684700e11c6a4d3a95a60e83593a03521c60bb3091121dd1b818b23d2db3b82632b045553f4264f203d0d31df1de2601f24f110e0b200817510d07011648900e14315b17d0fe18511119c4b00b654e53814a00f25d2453fc5a33f42f93dc32f05003051b17900100b3d93b53bd0020e75a20040060ab3a80003390aa48e1850751ee1e81b8bcf0e84455642df4130ae30a0000aa0da3ce0a57011ed1dda4d3a95a61b82d11c64fc1d90000da3340a60a543b3dc3d04151f11b88a93d453e0e80000da43b3dc41573c0e01b89b820823124b0001f448e4701851ee1e80a719c86e2ba0710084ae0c90a108f06d0c701e3d23d13ce2913580e85144ad4ac3db228185,
0x10df11200500b4b02283db4ac4ad5143582912e33d13d224f54f3a13d30e81c614a0b60c40c30c254e53819c1111b82082310003390aa48e1e81ee5d21f0208c633023773762db03432030b00100094a4223ec44644945943c44a43a44244d4041ba30ba9500948b00500100094a44643c44a1ba06e074320a9a59005521623b11710b13723c22f0300d40780251231fa04100094a4223ec44945944d1ba06f30b9fa0303202ac3210b72f922b1f133958a3340492340bc2c02d916428a45f1ab22c2024003ff30b01500b3de36f0000df0122bf49d00210121e0003390e047c1840a51f01f33ec22636a44644945943c44444a43a03f2acbdd4893204e800b1e700033947c1840a51f03342268de36a44645943c44a43a4112c83db3398111781911563963953942c333230b10121e00094a1841f03341863ec22636a44644945943c44a43a03f18230b8115ef5ee3e60001841868de18214d2c833292323c32019034733a3391ef1ff19311301830b3323210b72f900210121e2bf01536f00094a1841f03341863ec22636a44644945943c44a43a03f18214c30b81117819115623620d23539332532300018418603f1823d03d43d82c934781115617819139116c1b932512830b33e3391502a422a3682bf0b833100094a1841f03341863ec22636a44644945943c44a03f1821ba14930b8111561781914f916c1b939312830b33e33a15025b25a2a32bf0b833100094a1841f03341863ec22636a44644945943c44a03f1821ba14b332b2030b10121e00094a1841f03343ec22636a44644945943c44a4121ba3d12c830ba3348900094a44943a4053dc1bb3218090302954d236019000500100094a1841f03342268de36a44645943c44a2c806e1ba32099023c48812310121e0001841f03343ec22636a44945943c4123d12c806f30b83d2bf3213203d93b55a33bd00200f10121e0003ec0082bf86e0712ba0084e62690060a90b420b0c90a108f06d04a0c730b3d42d10660800b833106b24b5a841a4042283db4ac4ad5142912933ce3d13d224f19c1111b80000100df02754f0e81c614a0b60c40c30c254e5380003390aa48e1f34223ed24bb0b04c54f0e81c614a0b60c40c30c254e5380003390aa48e1f34223ed22b30b81137337237100018418618255633183703b44a46d4ed00e10407830a4d401f1370294e112300930003507a58b02d0052913ce3d257f5805815820701750b201406a04b0d324b1111b82432e60e81c614a0b60c40c30c254e53848b27f5a841a4040100df00100b0003390aa48e1f34223ed45922b30bad22e803301902f0003390dd0a522b44c30a80e4d410401f1370780294e11230093004ed48b27f01904d04c58b24b3d62e833444a2d24b10490280170830520bc0c81180d00c62d91a61701640b322c26117b2021f40114b52fe2ad25f00500100b2283db4ac4ad51424f2d02923a13d319c57f58058158200002754f0e81c60b60c40c30c254e5385a80701750b241a4040100df1111b814a0003390aa48e1f34223ed55924bd901e119648b00094a0741b21b45936d73002fc3e2309cd414d29512000148b00094a40543a43c44644a07407130080929429523300500148b00094a40543a40f43c44444644944a4530743dc2acd1b0301790001be3ed03f45907527fbb51cd04515000210144f0003ed3d0009269c673f700206508f04a4f327f0c72913d300022c21e2202222240dd42222841141644674060322a24bc1a0b21191121844041b801053204c1da2312082300ee2401ec1eb1ea02402307c03c04405807224b3574b02283db4ac4ad51454f2d02923a035944453a44653c3a13d32432e60e81c614a0b60c40c30c254e5380003390aa48e0a71b8abf2ba3d90083b54e63bd09f09e10601206006230d10511211949d0270020c71010a221e2302082311da0001f422c21e2202222246095d25b45b65ba5be5b85c05c422a3ec1b899c1da23024b1111b84b014a0003390aa48e18519c9121460f409c0ba06807f1541530d614200e07301f0663ab02930a0d20da0b32d128a45e1f43d42ab3fd3700a90c90a108f25e0c70b804c04e12302500930930014d1372dd2ac08e2691850054b02283db4ac4ad5142913ce3d154f444,
0x148e1e81ee9144170088de0392c92db81b0310fe2d11163d410d02000837131704f20405700e0224cb40a40947a13f2db44a4b118b0280831dd0ec1b200100b3a13d319c1111b806c2e30e81c614a0b60c40c30c254e5382f93bd33549d00238c00f0060003390aa48e1862294171800080751b61b88de0393e11ed2db96211a0842990112eb22c00855f4e24fe0060023bd2ec00018418640618041c0088de03917e2c93e12903e7391b8f38005d11605e10d0084e22f93bd04539014315b17d0fe01b09103113d0092d106b10f1003d40113df3e00201290c01322c33711720941523b200737f00200600c4df48e00500104100b01e35803224f01c2910f72930383ce3733ad06c2e30fd4be0000030003391f40da0dd1840a51e81ee45891422942341741d380bb53f800014e530390bb55df0452ed0020008de3ed3e13e73e329038f93f4b137a08300e14737c1121a80a00ec03b02803744a47a0221a510a00100b3a13d301a3d20003391f40da0dd0a51e81ee2291f22c90390751b21b41b61ba3e238081106b14012b08200018418641440a18017c03b37f81106b14012b08200737136848e3573ad35503224f01c2910383ce06c2e30000dd1840a503c18622903e1f3373aba06e0710123a349d0020008de3dd3d43da3d800337281113205b1520c500018418641718017c413039371ad13d40660200800000dd0a52291f3412368b340493d60bc03a0000dd0a52291f341c357ad20172e81180390000dd0a52291f34163558d105105434c34a0073242d62a90bc0493343d60653f735d04b1972060cf0ad0b30d006a2df35209c0ba0c608301418b23d06807f05203e1222db3b83bb3b913e13f17e2632b040b4c61cf20433a00e51a37b0fd0800f635b35714315b17d0fe35501b4fc0660312d13d40a90711e006e2ba0083bd4f74e626932f00607e0b441720b0c90a108f06d0a204a00100b3582912933ce2e33d13d224f2d02923a035944453a4453cf44653c3a13d32432e604c0ee0030104be36f0000003391f447022c0dd6091840a60a51e81ee5d37169142272a980755c05423708a00003c3dc41303e3e14162c92d68072d60542a908a0114df3ad00005b48d48e0030001849143dc41303e40440640840c41441d4172a98180b00a744e4af1180172d21142e845906406d3d208f29107e35800204a0000dd1840a591422714c0036691f340440640a40e40840c4143e035d91204747b0172d22e806435b3a03590001f44700dd0a51e81ee2270081f01f235b82844a0ec47a1120901830cb0490e93340183d61941580651f33f706d3d20023bd0084e60b424f08f29120b29300604a0001f40dd0a51e81ee2270081f01f23e135bbf70650643d62e83342d205903303f02f17418e2641d504a06d3d208f2910003390dd0a52270080751b93578653f73d64f33342d205903303f02f12d0d40ca0742d917022c17b3310b85a804e41a0552773df2181e31e221702510f00910051b48b00500104100b00040401001b0312d13d40a907106e2ba0a13ce0c93d106d3d20084e60b424f20b29326908f29100604a00033922c0dd1840a545822a9142273ed074355aac24b21e04c0c735307017510501249d2bf0a200400218448f01620800500100b2283db4ac4ad51454f0e81c614a0b60c40c30c254e53819c1111b80003390aa48e1e81ee5d2208ad14fc3d40b70202f90543320d125005134c34a33a0073243210fd04206c0380f701c03201e02701a3582912933ce2e33d13d224f0030100122bf49d0024be0000040160000dd6091840a61f13343ec2293538920111f62ee1aa29820d00000018491440a03e0392c334c89848a16f1ca23600091441040e03e0392c534ac7f35f00091440403e2c133a8512c039038f3220002ca2c868d3398073423b22342c30003ec03c3cf42340403e2c932183703b44a46d4ed00e10411701f07802932030a04d03507a58b02d0050012913ce3d224f48b00b0003390da0dd0a51ba07422b2acda83022661794d20300340001be91443a4591ba07524b8092201fa1951804890000723ec3cf43a4591bb21e8092201fa19518048930b5a82ac0122bf49d30a38608504d04807a04c58b02d5860020c71010a221e24b027119,
0x10c40c30c25380003390aa48e0b680810d4f11161cf00e17d3042032af3032f90fe13e3bd00904510f10039001b3df3e000200603132100c2d12503d40110201020ea37a0af05734c34a0073a848e0fd4be00000303a02204203801c03201e02701a05f00500104100b3582913ce3d13d224f0003390dd6091840a543c4585ff6032293049412ed09300018441440640a40e18603b3a88111020ea05b0af0570c500018441941d18617c41303937a8123212bf49d00200c00042340403c03e2c93ec321b2104501239049d2d600200c2db33a0fd4be00000302004206c0380f701c03201e02701a05f0c72a904c3d40ee0142d11685443ab1da2283db4ac4ad5143582912933ce2e33d13d224f54f2432e60e81c614a0b60c40c30c254e53819c1111b80003390aa48e1ef2d68d105105434c34a00732400301000018491441041440640840a40c40e41303e2c02c82dbae80392d23ad03301102f10218e0af48e1d603a2863d61e005b33403d0c505931e26b00703f28444117400826510e51c17e00e2d62b22b130630512200910f1005a33f43df3e03bd2bf00500104100b2933ce3d203224f01c29106c2e30030fd4be00005f00600200f0003390dd1840a544a4582294234138de0082d68073712ed48e3ad03a0393d62e83342d205903303f02f17418e2641d503224f01c2910383ce06c2e300300005f0003390dd1840a522941303e0751b92d68084e63722690060a90b420b0c90a108f06d0a204a0005ec5ee5f05f45f65fa6095f92272a98c704a05f0042a904c0ee1682082283db4ac4ad51454f0e81c614a0b60c40c30c254e5381111b80003390aa48e1e81ee2089412ed0930072d60203d42d13a81d61d530718e00904510f1003903df3e00020790f548f01611204702f47b0170332d22e80392db37333a0fd0420380f701c03201e02701a0c72a94be00000300500104100b4b02283db4ac4ad5143582912933ce3d13d224f2d02923a035944453a44653c3a13d32432e619c04c0ee1682081111b854f0e81c614a0b60c40c30c254e5380003390aa48e1e81ee9142a983d13514b06e11e07100837a2d60510d105417b1b01a438034c34a00301000600f5a33bd01600033947247447c4801840a591441040640840a40e03e2c04161f13e10080751b21b81ba4130392d6ce606030d10606a3520c601423d0521223b813e2b14c22af00e3b137a00100b3bd01600033947247447c4801840a59144104064081f10080751b21b81ba17c1822c900537a8113e725239721219200000018491440807517c1822c91bc1b53b1cae1060620c608305203e13e13f30437a00201600033947247c0a54104061f107514c0051bd37a8083724ae09f09e10606209c0ba0c608306807f05203e3bb3b913e13f4cd4c730437a00e14315b0fe01b4fc03100100b0060023bd01600033947247647a47c0a60a541040640a40e1f13340080751b21b81ba47f3a885123726c0002ca2c03e12c42c269e380c7a02244a05702804f0ec44e1122c30f50453902db0023b23910072ed1830493343d603a3803ad01e35803224f01c2910383ce06c2e30423d13730fd0274be0c72a94b04ad04c0ee16820854f2284ac5143db0000031111b819c0e81c614a0b60c40c30c254e5380003390aa48e1e81ee9144172dbc7a44a0220280570ec04f11244e01600c01e35803224f01c2910383ce0423d10001f40dd0a51e81ee2291f24171ea0398df39188437f16300018418641440640a18003b2ed9c00082ed0aa0a00811120ec02844a47a3e51ce1140220180570b00a704f05144e2db34c34a01001a3d203224f01c2910383ce0423d133a01e3583730fd4be0000031830493343d603a3800270c72a919c4b04ad04c0ee16820854f2284ac5143db0e81c614a0b60c40c30c254e5381111b80060023bd0003390aa48e1e81ee9144170088de0392db80e2b230630512201406a06005e05d0083914e22650811122db0c02432e603224f01c2913733ad06c2e30fd4be00000318304920526417400910f3df0410051003e02bf00100b03f0593343d603a3800270c72a919c4b04ad04c0ee16820854f2284ac5143db0e81c614a0b60c40c30c254e5381111b80060023bd0941321520003390aa,
0x153a4453cf44653c3a13d32432e60e854d0275a64b00002291843ec3cf4223dc4830aa1ee1f219b9120470170f51250a653854f47b3a03592cf24c0e854d0275a60002293ec4224831f41ee1f20a51699320111523ad0030005a200091403e17c18203940c41714aa690840e316208911a1f115022b1cd2f90b708a05b0540c50004104061861840392c914e00941312f8910be13d3f406b2a601128710210a0ea0af48e1a505703a0223d647a33444a0490281080560073a803224f0423d10383ce2fa01c29101a3d23fc4ff0023330000032bf40441a01e35801005f0000dd2294220a51e91258c72321b31dc12511020a5a635a12f51e51f44400022a7340e111094a29d1ad26a19b0c71db20913020a1695a629612f0e853a52152000022a0da735130d460e802d3a90000dc73b44722b3898384770c70e85143db22847938938853a00022640b73522a5f6388a501ca1aa0002c891403e1833b18511b90d10e305434a00707b0030100002c891441341003e2c040e555304cb54b415a1f416400018418641040603f2faa0d25026923608407b15118d1630072d30ab00c0030000008df91441041340640e40a03e2d38d105105434a34c33a51a33901000c36f0000ab0030008df91441041340e40a03e0392d3b3a2db01504b0800cf1970ad2060b30b24761123a701600c10116836f0005321460f408e53d02402307607c03c04405807211113a1bd1e61e558b21c1e41e701d02e41804d03507a04c02d0c70c200b4b04e44e52284ad5142933d22cf24c2d02923a035944453a4453cf44653c3a13d33ab2d13d42432e60e824e35a0003390aa2281845f05ec5fa5f86035ff3ed6090081c6ad30b30150b21122d61680081c64f73355a338c49d3bd00f00200608e0f414601036f0000c300094a1f41841ee3ed00844645943c44044a44845344f5b45b65ba5be5b85bc5c05c45c39148de168cae0621060005b65c014e14c0051f12d6abe28605e1e005d2081ce05b0c50073a82db04b0800d00cf1970ad20633a51a4f733549d00238c00f00601036f0000030001840085ba5be5b85bc5c05c45c39148de0053e740603e1f32d3a690980e316f0890d933c1f025b25a2be0000081868de0053e740640440a40e4104142c90391821843df3e12bea2a1a029913611a1f61620920842aa3bd0001840081868de0053e740640440a40e4104142c90391823df3e114a2becdc1f01a01ff1930184224ae0890e32690020001841868de14c00540640440a40e4104142c90391823df14a17c2aa81116b16a00018418618217c554269ad32be0c403d2ec00200f5a33bd0000088de0053e728e29020881116a0982aa0e316f5570890d942d33d45745631d38e42500018418600540c40e4102c903918228f1ce9680150cf0ad0b30b211230d45142303d42a42945b08e0f414636f00000094a1f41841ee3ed44645943c44044a44845344f5b45b65ba5be5b89143dd29228a68c0053e61689680b30150b20cf0ad1121b80aa0c42ec06e07108e0f414636f0003bd4f733549d00238c00f00601000094a1f41841ee3ed00844645943c44044a44845344f5b45b65ba5be5c09143dd8de0031c6ba800705319c48e0ca0b53180dd08d02c00e0d716d50a0d812c09b12d07532016846d48b0303e041a51a00500100336f00040401000094a1843ed44645943c44044a44845344f9143dd68c3e640a40e40603e168b7206209f09e0005ba5be5c03dd8de0031f11b8ac22500111291022380ea1720af1a50570000001849143e603e41941d17c03919c8090751c31441160000724484533dd3e60741bb1688182fa1ce00014e14c14a52b0c488a0542db00733a3a801504b0800d00cf1970ad2060b30b211207308e0f414600336f0000001f41841ee5b45b65ba5be5b85bc5c05c45c39143dc0c38182fa1590aa0cb1140085a55a34e63f73bd00f00200615f0650900b420b08f06d04a0005ec5fa5f85ee5f66035ff0082270c28182fa1591140aa0cb5a55a30083f73bd4e626900f00200615f0650902a90b420b08f06d0a204a0c730404c3d647a0ee33444a0521680490280c623010805608e2082d61111b819c2d054f24f3d23d13ce2932922910e85144ad4ac3db2281c614a54e0b6,
0x18fd29d02754d0e835a4be0005a605f2e93dc0304d20341db13f1d400e1fd23a2741ac2392701922122722f22c505a0000751ba1bc2fd22929da9d32236f00005f3dc18802024e0e835a13f1d400e1fd23a2741ac2392701922122720341db0304d22f22e92c505a5a610b0000751ba1bc2fd22903e29dd1a47f35f32200300091454803e2c13228f00b61113031ec1eb07005051339e32c02b29e4db3a101a2ce0853d33d224c3585a600007594a45843b4472290dd35ad402a029f2f33f02320000750e032c3323366f932e3300ab303d402a029f2f33f023211129d2cd0f02401ec1eb1ea07005029e5380270fc01954e54d2e71c92e90304d20341db18e1d500e1fd23a2741ac2392701922122722f22c505a5a60000751ba1bc2fd22903e3002c00db29da6930448e01a0423b101c54647829d5893a14460d502b0881c83dc5a600300005f02024e03a35c53854e0500304d205213e2030683bb4cc03e13f1d403f29e0191c92e90fc2e718e1d517426400e1fd23a2741ac2392701922122722f22c505a0000751ba1bc2fd22903e3002c00db0a729dbf701216d1890e12111bb4375095072702102af49d00209d0001be0751ba1bc1b41b22ff2af8515f15f05f20112962532f63661ac0000100009141840751ba1bc2c03001b33028452af23c58d36339000209d0001be0751ba1bc1b42ff2fc1b22af8513e75f75f62ee01148e01c3cd2d008705213e2521922543030030000105a205f03a35c00022903e0db0751bc3390a72c03001b52edaec0c406e0aa0710084e616d0c106f50321150b4343285015000060023bd09d0002ff0082fb2af87b00726937a01a48e54601c3a158902b03f03e05217413f13e4962641d420300e1fd19223a2122742725a600300000100a02024e02222503a35c1ac2965a205f00022903e2c90aa3390a70db0751ba1bc3002fd29d8112532f63665f358e29b00000a0009141842c91ba1bc3002f7296bcd2d001c08748e05201113e3e725225430300e48526a1ac00300000100a5a205f03a35c1cb00022903e2c90aa3390a70db0751ba1bc3002fe2fc2f626a8072ed37a03203848e2e547701c2434445890210a303f01407f0521741223b913e2052b14c42af5fa00e0551925a600300000104100a5a205f02024e02222503a35c1cb1ac00022903e2c90aa3390a70db0751ba1bc3002fe2fc2f62f826a8e854e24c5382cf0d508c5181272092325a640401005f0002293ed3ce4040ab2098e82e724c2d22cf17608c14815c0000e00ab1ef23295d2092ff0f308c2cf24c0e82e72d21762325a60002293ed3ce4040ab1f21ee20980910f10019a0d553854e0e824c2cf08c15d23120a2091815a60053e00013df41a40401004100a05f0002293ed3ce4040ab1f21ee5c6232ce04124752900ef53544a2d154c3d52e40e824c2cf08c2ff1810000e03ce0ab1f21ee5c61f42319db17c0001be3ce1bc57f2309db3024890340001be40443a07520a8d553818454e4120e80ef24c2d12cf49008c2ff1261b30855835a600a05f3140002293ed3ce4040ab1f21ee1e843b2099db3e21b348b0050011dc04100094a3ce40443b0741b385542e14c21026f26e26d0003023ce4046c31dc80e3773764073750001be1bc1ba57f1db94c3e24d417c00500094a3ce40407443b1bb1b38184204214d348b37e15d37d31119a1261122071da2312303c608c3c524a1760d515719b47b2d22e803914a22b20011b1f11c108912f0e35383a101a44506c3a02cf54f3d33d23cf2e335924c0e854d0273210120455a600300500100a49d39000200c33126911f36f5a200005f00022903e2c917c1820394060091adb0b21e01403e18b05207002f01b05002102b12e0870860461c81ae1110800f63613de58258158057f4c335519b3ab00500a05f2cf24c2d02924453cf3a13d32432e653854f2d13d40202d22e80390e854d0275a60002291844043ec3cf4224123dc4160aa19bc120c31050eb02402303c07607c05807204411116905f2cf24c2d02923a0359444]

def c_S1 : List Nat := [
0x107d1990001f303e5b400859d6e140640840a40c40e4104141f40a733943c44644a0744406926964184854534131b181f00e0290d70d84d416809b0751fd10f0012bf07d48b46d03b0970c800500a0df0001f31845b400859d6e15b65b85ba5bc5be5c05c41f40a733943c44644a0744404184854535c38de06f168cbd56337a4ee03a02202054b35c22524e0001861840392290db301abf3010e74be0fd00018642303f0fd8115a209216b16a0d306b08207b12b00000091441040a41403b35fc440443880ad0001f322622a0a75f640b316ba154602301a0d00001f30db2290a74112f281819338d4221a04ae0083bd0060020008de3da0023d40082c581819338d4221a04ae0082883bd0320122e549d24300200602408913623400c04b25005b37f16c26916b0cc07b0000df0e83fc34209208220d18d00006f94a1f30a73010dc0e00aa44040a40403e03b410288d8c1d146d1544e101d0360480c74780654460aa03c0c40d20cf2ec15106e0d907137228852d10e0050df57f5805815822283db4ac4ad51424e22535c0e848b20a28c14c0013f43bd01249d23434200200c00006f94a1f30a73010dc0e00aa44040403b5562c93d43da73f22800328882503604e0c748d5102283db4ac4ad51424e0e800006f9143010dc0e040455622836a3dc2888073a82fa3fc04b0d00cf0ad0b30b202402303c0440580722433a14464442d02cf2e63d353c53a29224c0030000df0001f30a70380dd27282501b04e04615e2d10c33d43722a900831b4e62bf4b03fc01207d08c28849d02402303c07604407c0580724f70020062430b43a106d4460c94454440a13a020b2d008f2cf07e04a2e624f3d33d253c3d13cf53a3ce35929329229124c3582720e82e92c50100df00006f3391f30a730103920b9301103a90000da0e12e98c701d02247a44a12c1fd0b52720e85144ad4ac3db2282c500006f3391f30a73010392260e027281b02504604e0803712742490f928c12714c11f36f5a21a60ea04f0571fd44a2d22d13d52e72e40000df00006f3391f30a73010390db2c582f0d44c307400006f3391f33014834044704162748c70190392e82d20a402f0d407411837127000004f0ea5a21a60570df2283db4ac4ad51400006f3391f30a73010394192260e00dd272bd40202d10c704653d01b02504e0802283db4ac4ad51400006f3391f30a73012260e00dd41227083b12c0970b50c800048533906f3010a71f34181fd82c2680430960001be1bc1ba1b244644a0711d28090780961171d200007244644d0741b51b787800910409600e2681b500500148b00094a3df44644d44a0744161ba1b21b41b6d900c10740dd0d400904308d02c00548b00094a3df44d44a0744161ba1b21b41b91b584f37a0570073d04f034f5460f206d3f72640bc0c80800a509704603f03b01b1741a80fe2651d71161fd2b204b11204705c44a3d533447c4b05233ab2d12e40600243053062b11220140211113f007020a2cd2401ec1eb1ea0f00505382432e50b405e00807106e0a905d38f06409006535c29e28154e00910f3df0411003e041a51a4f733504539049d00238c00f00636f0005a200340401000404a0013d85720a20c704c1b62281a91b51c91b424e1b722554d0002280db03e4585c71b4ad00583cd31608f0600242432e50b405e00807106e0a924e04539000200605d38f0641c909022506535c0a254d04a0000db2274041f40a75c73d12649cb00e13e0002280db1be0751b21b41b61bc1ba1fdd4606d3a13f702b08f11158930339d51a35f4f733536f4be04501000000338c39049d00400f0020060f02401ec1eb1ea0640650a204a03f02f03e0520700500c729e28104c17418e13f13e0340303dc2641d51d42031db4d200e2f22e91fd1921ac2c523a21223905a27427227035c54d1b41b51b61c91b722553854e2281a924e0000752280db1ba1bc2fd13ea311761262321fe35a0fd1a924e2d22e73350453900a254d49d00238c00f00604a0000750db22771670a56703f35f91206004705c0f60240a41c83ab5231114b02d12e42d22e70f053854e2432e50b405e00807106e0a924e04539000200605d38f0641c909022506535c0a254d04a0000db22771670a4220aa35a,
0x11fb2432e504d02a05a01f0550dc32843300000104100a3495a811903624e2964ff5180d553854e0105a21fe0000719141bc0ab0db1f322b1ba2fe3006d0259cd44d21881005272dc19a3111980d51760ef5380a22d22d154e54d2e72e420304539034000933e48b0010051264b018f0000091f520381836925911336d3a53361ef3aa2632b01cf17e46b4693b71c43993972711bc4d420306c0f701c0c753e0852b937e37d30c15d1fb3c63c535108c2434453a02d02cf07e2e63cf2e335929329229124c3580e800933e00518f1264b001249d3403a922839e3b22e91a90000091f50da2038183692591133a53361ef50550242f46b4693b74c940820300e14315b17d1c31980ef2d13d43320203b12db32102754f5380550d514c21026f26e26d19a3e24d31db00104148b00933e00518f12604539000330c3512d029237d3c53a035937e3c64453cf53e0f72930383ce06c2e30423d133a2fa01a3d201c2910003fc01e0c708515d08c2cf24c4b007e01249d3580e80040e53401a92e93b239e2283a90000091f50da1ba20394c01e0550c721026f26e26d0853e215d08c2cf24c3580e854e5380d519a1001db51b04a09d01345c0023f900104148b00933e00518f1264b03a922839e3b22e91a90000091f514f3408273df0c710f03619a1980d50ef5382d154e54d2e424e0e824c2cf08c15d0261db51b04a01345c0023f933e00104148b1264b018f3a922839e3b22e91a90000091f506f33e9bc3c053e2b915d1fb08c2432cf07e2e624c3580e834033e01249d4b01a90000091f506f14e33eda41d71161d62222214f42761880390220203843111980c72901760ef04c0a244a2d22d154d3d52252e71c92e424e18f1264b01fa18034033e0453903a922839e3b22e90000091f506f14e0db3408272780c710f03619a1980d50ef5380a22d154e54d2e424e0e824c2cf08c15d0264d21db00148b1264b018f3a922839e3b22e91a90001f506f3ec3011ba340bb630c42f3511ef2d01133cd01801c0a748e26907b01a5463a124a2b833e3b93323b100732105530103a0272181e31e22170150c710f5a703619a1980d50ef5380a22d154e54d35c2e424e0e824c2cf08c15d36f0262dd4d21db4d400104148b1264b018f01249d0453900030000040e53a922839e3b22e91a90000091f506f14e30033ea2e00e22220532b3c134050c0e92d40180c425b33e22d4323bc28e4143cb33447c3b90073013b80b72f93323b13210270c703624e0a254d0030453900155a71980ef2d12e401249d36f0000040e52dd0552181e21e321710f19a0d553854e4d204138429044a3d53111762d22e70e824c2cf08c15d0261db4d448b12600118f4b01a92e93b239e2283a90000091f506f14e30044733eba124a5462b801a28e07b43226933e0b02a43b10fd02754d00005f0000ab0091f50db06f2291842c82ff03b8de1493b9da432b43522235037c1d500000944c44e06f2ff14e3dc1b93b8acf24c08c0e812754e51a5380d55184f74043352bf01000649d00238c00f36f5a21fe0000671a900003c8de1f30ab0083b5d141a90002253b2cad1a90002233a9cac1a900022139ebdb1a900021f2e9a281a900022d228a4e2e91a90000e11a9af93f10b74542b53751ae37657f5815823de5800020130001f34120a71bb3d40710e06d037584657b08b3610800001f34120a7337376c464780880480680951d13722c50f209602d3770c73762b51ae08b0462d10202e424e37557f5805815823de0800132283db4ac4ad5140001f34120a71bb3d40710e06d000837582b03e3a138a5460000a70db33922b5f737782b3a103e54609606d0f23630900132250000a71bb3d40710080db3393dd227376b721d12c50950f20682b50961ae4b136102b08808c0723a14462cf3d353c24c0e857f5805815823de00a0df0130001f34120a71bb3d40710e06d00080da3758e81102e62e4585448447000734369110bf30185431590e93720cb2c50023bd0000088de3d43e33dd3da3638c70a90203d44680e82e42d104601b0dc0e00802283db4ac4ad5140001f34120a73391bb0716d00e03dc2b5b722c50f20963200091680d91360c32d32db15e00500a32236f5a20000df1b14d62b540f2b7207,
0x10440001f43df40b47647a4801ee0a736d81406a1ae02a04b3610c11121900fb05604705c0e20fa11c2410f50370280170330310f00a63ab0001f40718de3ec0aa47f48348522648f36a1842c83df4154801ba0a53699110f002124119e3401bb19512022032c2432e503204006133e54601a07b26900a2d12e40a253844b54e0391c90073015a23143b13210030fd02754d0000040001f40718de3cf3ec0740aa0db2294043df3dc17c32c8244fc0601900008de47f22636a1842c83df3dc4801ba2fe33434091204b05604705c06a0280174fc1112410210ee01429e10c02a0c105514c21026f26e26d3e24d31db27808500500104148b2d22e744a3d53ab2432d12e40001f40713ec94a0740aa0db4234045ea3df3dc41173a41573e43b32cd2806001724106a1110ee01402b32c29e4db10c3c30690432780771034d42d22e73a12430000713ec94a0740aa0db4233df41173a41573e22a1bb2788512ef29801133e01032236f5a20003b100091441703e03b2c817c2c633ea0f05121f2ee13201032236f5a200000091441703e03b2c82c617f33e92f2db0203d42d13ab33633a0072fa35f3fc01a04206c0380f701c01e0c753e08512524307e2e63d23d12e33ce2932913580e801249d0030000040e52593a922839e3b22e91a900000907114e0740da33684e0dc4d40e03361150ce0bf0950b912106807f05209c0ba0c61070eb08e11204701747b2d22e803931201b0310b72d12f93d43320203b12db1692032d02923a035944453a44653c53e0f72930383ce06c2e30423d133a3732fa01a3d201c2910000033fc01e0c707e01249d0f50a61110860702cf0b629e2ce24c00a0040e50851253580e82590453901a92e93b239e2283a900000907114e0740da1ee33680e01f0dc06f05514c21026f26e26d3e21db00500104148b00007194a07443b4043dc4491b21b41b61ba3368ec11202818310844a04947a3340223d605703a04f4df4430f729306c2e300735f0383ce3732fa01a3d201c2910000033fc01e3580001f49140dd4142290a51f01ee2c84173128c42a32d415046711a1620841ad06b13d0910be3f41af1610c00940392e82d216932120304539000735f0383ce3732fa01a3d201c2910000030040e53fc01e35800000914e0dd4142290a51ee2c91698c42a32d415046711a1620841ad06b13d0910be3f41af1610c00940392e82d21693215880f53735440a61110212c90140b60f929e10c1250072fa35f3fc03201a03801c01e0c73111bb19512022020304539000300000148b00a0040e52592913ce3d224f07e35801249d2432e61a93a922839e3b22e900000907114e0740dd43a125bd42d10203ab12f1125881460f408e0f509c0ba0c63730a61112c90a30520b60f906807f29e0950b93300d61422951d22030453902d029244453a44653c2432e600735f0383ce03224f0032fa01a3d201c2910003fc01e0c707e35812531148b00100a0040e51bb12019522001249d2591a92e93b239e2283a900000907114e0740dd43a44a125ad13ab3d411202012512f3215881b21470f52c90833730a60b60f911129e02b13c4db20304539000a3a13d32432e600735f0383ce03224f0032fa01a3d201c2910000040e53fc01e0c707e01249d3581a92e93b239e2283a900000914e0aa0dd43a1ba2fe22a447125a9504d02d07a2913d224f0000711be1bc0dd1ba22b311b0004d02d07a0c753e01e1991271121451340f31fb08c2432cf07e2e624f3d229124c3580e825915723220301249d04539000a0040e53a922839e3b22e91a900000907114e0740ab25980e0b110411701f0de09a0dc0b507404e2591bb12021e4c12cf01d04c0364c30c75a80db52702011931218215e1fe2a04122670d52901760ef5380a244a2d22d154e54d3d52252e72e424e00500148b00a2321a93a922839e3b22e90001f40719143cf3ec0740ab1f00db25985543632a0ff0de0a80b15902b010b25929604148b00a5a21fe4ff5180d553854e01001d22502e35c0000719140740ab0db1f344d22b1ba2fe300259a1605509a2f011704100007194a07444d2fe3002f62fc1b52b0d9025325448b00a0009140741ba2fe3002fc18326380e2534952540112fe2ad25f1a2199,
0x10c74ef4f30391821123b824f2e83a922839e3b22e90001f41ec0dd5b41e81ea1ee7405c622a0093b9c9d0120021050160005b40091f13b88e82e73cf2d24450a40760470ae1a90000a770a1ed39680e22949c0010001f494a1bc1f21f01e91b21b41b633839491205604705c0970a423f2cc2871612a61af3f40be19e48f39501409913a04b0210241113943ab2432e504d2c32032592d12e42d22e744a3d533447c0c72780a254d3360453902e93b239e2283a900000907114e0744152c39ae5775765733950000aa4834854891ee0a71f23323361f43383343959125505615511ae3963950001f40aa4834854891ee0a71f23323363383341f039591205605c0970a456732e0e20001f40aa4834851ee0a71f21f03313969081120a55585624420001f40aa4891ee0a71f21f032f395d2b1ae04b3611120fb05604705c0e20fa11c2410f50370280170330310f00a62d22e744a3d553854e3ab2432e504d2d12e40001f43ec0aa0db22b41544b0a53948e619f0f60009141bc22836c3005d37174223068e609904b0210240009141bc22836c4154803000a730580e2b13063050001be1bc1ba1b858f2b18111781911560073963953941a32c32fe3324623f432c0be0c13692d72dd4d405305a02c02a04300300000148b00a0040e50191c901d22502e0c72780a254d04539035c3362e93b239e2283a900000907114e07441544a2c3afe25f0001861841825592fea9a3a536900094a07444d44f4531ba2fc0713002fe3698112fe2ad00018618418217c5592fea9b59036948b4d400007194a07444d44f4532fc3001b22fe3a5b323f41860be0000040e500000914e18418269d3de32c80e25349525400100a0009141bc1b83001ba1832d7a432e527803237d33951a32c00730136f5a20fd0270220390030000100040e51c922554d33600000907114e074229278b6929605a14d1bb02a21e12001407003f03b02f05006a1750590370330f01110721ae04b0b23613de58258158057f27837e05b28b08a0b70be2f93f42d720301249d04539000548b00a2592d12e42d22e744a3d533447c53854e02024e2cf3cc01e37d33951a32c36f0100073010035a20fd02754d0000040e50222250391c933600000907114e07422948027891205604705c0280171112782d22e744a3d53ab2d12e40001f40713ec18694a0740aa0db22918403b4154803df1821f01f2278b6d44644447847704203809308209809226907b2780215223ab2d12e40001f40713ec18694a0740aa0db22918403b4154803df1821f01f20a727885529a2142750c105305a1d206902a27803e0143771ae5501121e61e51b214702b0233a154601a00104148b02754d13a19e0990001f40713ec94a0740aa0db22941573e1ee3df1f01f20a77084112788724fc10548f0003cf0aa47f4703dc1f137e8a61110f50233a54763aa37e47b3a13a02d054647d3cd01a0f701c0cc2d74da08942c2871611f14521502a61af22b4a41cd20304539048b00a2d22e744a3d553854e2cf3cc01e37d33951a32c36f0100073010035a20fd02754d0000040e50222250391c93ab2592d12e433600000907114e07422948014d2d791102805805608e0000aa4854721e93aa9110170230474761120001f40aa4831ee3db41147c1ea1f21f01e83a591230f3833820001f41ee3de1ea1f25c538aa9536238a0520145170c606a1110791ae0b304b2f21823613de58258158057f0010391c92d03cd01c3a154601a00007194a1bc0aa0db2294154803db3e04074111f337e81104f13313217121f10a0c02871612a61af3f40be06b09112b0400000040e500000914e41741918403b2c941437d85543632a0ff0de0a80b15902b004148b00007194a07444d44f4531ba2fe3002f62fc3698520c61ae1a70b33610f81124d40fb05604705c0e20fa11c2410f53690370280170330310f00a611136d3ab2432e50320400614464442d00514784773cd2c223804203801c1f817109308248e0cd04f09809232c0b70be2f93f43323b132120301249d01000a2592d12e42d22e744a3d50a253844b54e04539002222503a35c32236f0073015a20030fd02754d3360000040e500000907114e07422940432c9120601460ad0f40eb02403c,
0x184f3710570073ad00300000091418440c41941341703a03e2d3b6f51a5a21791db20a0340030000001be91443a1ba68c0752a88ff0ca0094d407525f14400500b0000aa3393e641c4534701bb2a391207d0bc0810ae0eb0bb0240a507604407c1110593a035944453a4453cf2432e64b00000dd4893e641c0aa71029c8500f00301110ac0862bf0701314890b60001bb4700aa33907525fbab2431122e60eb0bc0810ae0bb0a52e007604407c1110593344453a04443d63cf3591300e835c25c43826556e46e27d4b01a900022a0aa3391bb70730107171025c8c706503a3a922839e3b22e900022a3e641c60325c80e1040a801f07807502932000148b1b700500094a43c44644a44907445344d1ba1ef8513e43643e50180a70b00020100040000398de14c1842c017d2912c819bc9d01200207e04a0c71253583a922839e3b22e900003918417d0dd22a00912590b59002525446d48b32020a29c01406807f05207001b03f03b1ae0460a50973760800bc0c811213a4db23e0ae2790bb1bd02102b08812e0760a316707c0870863ab3aa35708c15c2d13d452c02044f2d312401609d01300c10112533444a3d647a04203801c03a02234515a1a225f05704f0af0cd01511f25c00500100a2972a80842913ce3d12cf24c2d02923a035944453a4453cf44653c3a13d32432e620300003918417d0dd22a00922912591212715c1451340f30004041f41f05b515c91a1503321cd1252012a816201c29108400003918417d0dd22a0092298de125c121270f30ef08c15723219b0940c04672d40c42d12a33d415002011a32112f1250b72f92a834515a18c01511f25c2cf24c20316201c29108401249d0453900021a900003918417d0dd22a0092298de14c125b5348f15711215c1451340f33572e21251611ef2d11141133d41a441e01802026c41a0a70b02db0514ff1b02d52fb2892fc1a225f0af0cd32201020301c29134c0383ce34a0423d101511f25c34515a2972a80840453900b72f900200003918417d0dd22a0092298de14c2c8125b121113ab3b808c2cf24c2432e62030004149140dd0092292c841747f0a65b435791108c3571272cf24c00040441c0dd2290a61f32e2ae20094d412520a48c18106818b07f05207003f03b01b1ae0a50970461823760bc0c80c311213a07d23e0ae2790bb08e1bd3b82c902102402303c08812e0760440a316707c05808707208611f25c20100500100a2972a80842cf24c2d02923a035944453a4453cf44653c3a13d32432e620344a47a02205704f3343d603a0af0cd01249d1a41b02d13d402000003918417d0dd22a00922914e3dc41269f3d03e00a712584601b2d10253d406f0201900c70b40b732c2e21c03e51140180800612f90020a70b02db0513321010c05330795483de0103221a22fe2d52fb2892fc0c805704f24f0b30582d029234c0ad04444453a34a0cf03c44653c01511f36f00034515a0df3a922839e3b22e90003390a71f31ba18403906f74118217d0dd5c769f22a3e02e289703b44a12c47a1e10221900c72e20cb0085a300f1010e93a922839e3b22e90003390a73341ba18406f4185c80dd22a0061f036a2c814c1472900040082e2c240c90a13ce3d10000dd29214729028a0032272e28a70c44af0aa3f72c53bd01249d00206508f06d0a107e04a0b30c705803a2d03d63d23ce2922913580e847c3340a50bc0af2892d50cd2fc2fb0111321524c31a203f02f2fe0750782522544e10d811757f5805815822d21814b011f36f0000df3a922839e3b22e91a90003390aa0a71f31bc30018403906f4701b52548552142f029b0e459026836606f10b01f02502901b0462d117b1b03d420b1a40a90c332038034a3223723bb48b34c2fa36f2c53b920a3fc06d0a104a0144b10d00cf0ad0bb0b30520b20700c702102402b02303c07604407c0580870720864ef4f30390192433a14464454443a02d02cf1821481813961be2e82722e63d33d253c3cf53a3ce35929224c3562e20e85262e700104100b0000100df3a922839e3b22e91a90003391f40a71f37401818112f63660000009141841bc30017c1821b33668091f920b1d64d400500b0003390a744c1f30393e10741bb3bbbf40be4aa1af0b43a6161,
0x10933442d30fd01a04206c0270220390000009145fd5ff6093d75f25f45f61844132293c78200c71880362213a922839e3b22e900030106f5f958d2264483c681b0460290730e00001bb47f33906f0a71f13dc3c5ba154602306d2d63f71d90083bd08f0710453850650645100a23e10063900021c935c54d0e81a90008de0dc6640a71f1227385bb404c02e01d01903600a00401324e1c922535c54d0001bb07406f44a43c0db22b3baaba06209f09e3b802303c0440723a14464442cf3d353c53a24c0008de0a71f12900dd3a3ac52ba0000082903d48de3da3d82ba91207d2b60ae0bb08e20b02407607c0580001f43390394724744784803013d706f0a72708092703ba11218b2b60ae0bb08e12e07607c0581113ab1dd2432e62d13d40200c74454173a02d03cf2e33592920e83a34b000500a01511f36f00000404e2bf33549d00238c00f0061a93a922839e3b22e90000aa8de3013390740391843e74120082903d758758958b58e6d222a1dd82501b0090311dd37300300000500a0e81a90000aa91433907418403e6d03ce3d758758958b58e6d20da22947f0a51ddbab1121471072b608309c2df1dd2e121c03e06818b1c40960953ba4b04453cf44653c3a13d30e81a90000aa3393ce3d758758958b58e6d20da47f0a51f20711ddb8f0900640c73012251c90000043a922839e3b22e90008de0391843e73ed29022a0db3a3bb13c41290cd1720af2a301511f36f0000000aa4709141bb3390391842c64533e62a38512ef2980112510c40aa2a33c403f25c19b13905b08a0d12dc0c50541883c31c51113c203d1df1de1f20e000301000f33a0155a32f93bd0120f946617c3a349d00201314c11f36f0002270003010391bb07118422a0030a63393dc1c5aef0510112c21021720af01033a01511f36f0000009140391842c62c818217c41d3c48c23d647a33444a0493aa1082912933d224f2d02920000080aa0a50dd2275f81e90c28c70a90203d40e82e42d103101b0dc04e3a922839e3b22e91a900030107122a3393dc58c0a54123c395d2ff08c2cf24c5103e10c72093b52bf01249d0021a93a922839e3b22e900003c8de40422a3ce43a3dc0ab3c29ae2f753d48f0c31124b007d13a23e0ae2790bb08e1bd08c02402102303c12e07604416707c05808707237500a2270dc0e004e2cf24c2d02923a035944453a4453cf44653c3a13d32432e61a90003011841bb0714123d43dc22b0dd0a7375bf422b0be1f100014e3da3de0093be81108416b16a06b16307b12b00018641040641418403b3bc9580181f31590e917f0cb09a1960740de4430b512919c17248e0ca0ff1443b90084ae3bd51a4f733549d00238c00f00601036f5a20000030040130001bb30144d44f4530713da3d040603e0080393bb8a74430c009407409a0c417f0aa3f70084ae3bd0020060130001bb30144d0713da3d01840084040393e73b984f37a0570073b40530dd10305e00807105d06e0450fd38f1801371960b507417f04e0e01440ca1fa2a712309b12c0d407802502907512d0063900020030000040134d400094a1bb44a07443c44944d44f45345906f3b49651d00f829948e0a70b033e0910610400030040130001bb30143c06f18441d3e73e141703e0083df41403b3b49231370094d43001ef38437602d02e01903608527f37735c1c924e3cc0500e82cf1c82720721110a60b20f634841a3b40fd00000500100a4040100b61ae5823de58057f5813611a900091422b3ed0aa1f303f387a430212e501404d00022b3390a70db44b384ad00873cd05207a00022b3390a70db43d3769110a60210141ae0f63de58258158057f0e635723124338b2e50b405e0082dd4e205d4d43bd38f07e27f0450640650902e20a200639000200100a5871c935c2d22e701d22544a3d50270fd00000404c54d53854e0e81a90008de03f1bc30022b0dc227357afe17b0d31703050db11135a0f019f02754d0fd00053854e00091403f1bc30036c0db2271844800aa337357b842311762903b52320030041a90008de48344f4850083ce0ab2318c74152e23583a922839e3b22e900022843a5eb345b8c38700f0020065103e104a1a90000dc5eb2272e28e854d35802701e1a90004224052292e0,
0x13b248f3542433a14453a02d02cf4442e63d33cf35929224c1300e800148b00a0041d833549d38c00f0063131d94f10794e22b43372f807106e30e28320c2ec0c40aa3bd2b60020160001f122a0740713e70032c90da3b2bb94d429505201403e3fa3fb0a402102b12e1670860871fc1110172d22280072fa4af3bc3fc06c0f701c01e03201a00300000148b00a0041d833549d38c00f0063131d94f10794e230e28320c2ec3582912932e33d224f2cf24c2d02923a03594453cf3a13d32432e60e83544441302b43372f80c40aa3bd2b60020160001f122a0740713e70032c90da2293b29590c40cb0aa00839e12910a0890911f81710510cd04f16c1b926906b0610cc07b12b04000732230136f5a20fd03201a02702203a0c72b554d35c2250060020030000100043bd0008de22a5f60085fa0db3a9a0831d05d33d05e0008de0083de3da3e700539e85e05d00838f4e20b40650900640060022bf3bd1c922535c0008de0085fa0db2272b5ab51a90006d04120711bb3dc0a73391f31a9a881a90000dc94a4400a706f3010aa40403e4101f303b40a288b031a900033632c3323300ab32e0756f9303a321a90000ab1ef232d891a90000aa5ed6fb71036ed881a90001f03341848de2fe2261ba2c836ad441a90000a57091ef352d3e1a90000da22641543b341b1a1a900003c03e3d117d73144c31ab6a1a90000dc73f22644b41533fcf32280003e00dd22a740416228cef2280000dd74022a3d941630dc1d2283a92e93b239e0009145f65ee03e5f022a3d503b2e9cc11a90002283cf72f43b30bbe11a900022736b2df8c72e93b239e2283a900022a2262280c78e81a90000da0dc0e88a20c754d2783360453903a922839e3b22e900014e22a0740710092b6adb04e0d20da0f805515415316529a0d61420bf00e21623b10406f10b01f0d40780250293213200bd21b27a30b1b721e20a0832df35201902d04838603507a08504d04c0360622b630d0c73220151f13a445235336f2003f24a32e83fc0182d209913815801706a17533f0792433a14453a02cf07e54f3d437e2e624f3d33d23d13cf2e33ce35929124c3580e81ae2582e40b65382d10a64fc11157357657757e00300000500104100a0042033b80b72f924401238c00f49d0f504539036e34148f1570600be3f43d70020163a922839e3b22e91a90001f13e70090a6244b413bd3f60008de3e714d3d79613bd1af37e0160000aa0a61f10040dd3e73e137ecda2db07704e0b50da2c40551535652f00ce3790e400e26810b0d71e132a39c01f02509b12c24d32046d21e20a02d0352bb07a08504d04c01d03647a0c732201544a12a21b35336f02809c2df3fc0a009f2b609914e1382873a63a41ae25854f3f53f34a63d40b653806a0180c62d10a606011410637e17536e0f507e0be1614670b73b83410450120084e22f93f44b011157357657757e48f00649d39000200300000500104100a0040163582912933ce3d224f2cf24c2d02924453cf44653c2432e63a922839e3b22e90000aa0a61f10040dd3e73e114c37ece20810790490173342d247c2e700014e0a51f114c0030db3d0b6a3a82430430073ca10330105e0420385a205d4784770fd38f44644401c0270a009c0ba0c702806807f07a08f44a0950b93cd54d3d509f1d109e2620810e81c01f01a05412921141ff1932232d00181213d738d4221061d03d00030000043bd0453900020131a93a922839e3b22e90001bb3390a51f13ed071005223b010075a20fd3d00270810790c704901706d3342d254646f54d47c2e70e83893d33a108303e0960f22d64ae1d900300000410d2f90020133a922839e3b22e91a90001bb3390a51f114c0710053d03d08520c61211061d00001bb3390a54720711f13d13d781406a0430601030001bb3390a54800711f13df3caae50b42430c706a52b01404300906010302505e04e0084d44e205d0303bd38f0ac0450810a00790f511205604705c01b06304902801703106633444a2d22d102047c3d52e72e424e00639000200500a0040133a922839e3b22e90001bb1f43390a55d34591f24120db1e69ae3613de58257f1e51e60000aa3387041f31e5a613311a60b800018641918441303f3c9bb126909842d07b,
0x19141bc3008de41600803e2ff1833da0741d5b5d1113d90213ab0144622d13c21e029e1863d43722ba2c55342d210c2430b42a90c90a12282e624f3d13ce2932910e81c94e931b0640c700a2bf3bd51a4f733549d00238c00f0062505544b85594005522012d54b62893ff3801a40073b000317b1aa1ca32236f5a20000100009141bc3008de41600803e1833da43a1b944b44d22a22835d9113840661ae0803613de58258158057f3d93ab23144a2d22d12433d52e72e40392e50e841904d3115870014d400a04302c1f91d52de37c0009141bc3008de4164123e00741b907122b2de8790a41121112291cc17a0331be0db0e600a4b00009141bc3004163e01b944d36c2284830aa1ee1f23d98b13b909b0001be1bc44f44944d1ba06f3d8b3523125900649d00238c00f0008de07407148344f4850ab2319110170231180d00e63ca00036c9142284164111bc30048347c0aa3cb91103302b0db0bd00041641148347c0aa3373ca80e10411701f0780290001be1bc1ba1b244944d06f3b9cd400e07410411701f0d40780290093b846d00500103624e0191c901d22548b00d00022b4141842282260db8de2c841640b0aa0743df3d54403b8acb0e619e3de1900603b22432e504d02a05a5900da2732620ce1660b95865870673af2d22e748b46d01d22500500d00022b4141842282260db8de2c841640b0aa0743df3d54400713b88330db1110e60241990673af00036c4142284834160aa1bc3004805c53b2b3e0070393010005a20671c900003e03c0db2c817c2c622933cb6902e01d0190c105a29e02a3a21c922535c0e82e64d400007494a3df07173f33830044a3138514943640180b00a70020002ca1842c08de2c814c2c200529117d2ee8183e40b00a70112ee0d32fe1aa2980020004d00040008de41414c2912c82c3298b690530c105a10302e01d01902a0430c733f0321c922535c0b42e50e82e60003df94a73f0740714152f68e824c54e2cf53808c0d51d81843352bf15700649d00238c00f0008de1f10ab1d882a0140531ae0e609952f06a5220009141bc07132c32e3303325c53340a54152281f24802a48180b00a73e40112ee05125b2ef32236f40206b0910610fd12b0402da0020004040100043d738f0641c901606535c0a254d0902250001f10710db2273df0a541433930103b25b9660da07f37f0ba36444401847725b2a40a109e33c36346f0690770cc16c0a924e38f0902250084e20641c93d706535c0453900020062ef32236f0610400fd2da4040a254d0100000040160001f10710db2270a541433930103b2c81842c525b8512ef29801000091403e2c62c82c01812efb690530c105a02a03f01402f03b3ca1ae09957357657757e00a00401606a0600001f10740713df4803340a571170b70d41526586d3d239e0e80b42b50008de0083e70052275fa1fcadb48c0530d20f83272c40da07746e4d426501547f2953001a716602a34d17306934b05207f01418b03b07006801b4db23d3fa02102b08812e1670870860a30a40970461fc4fc44a2d22d147a2e83d40900640a90c73b848f3542433a14464453a02d02cf4442e624f3d33d253c3d13cf3ce35929229124c3581300e82f607330e0712830a02b406e20c0cb33736f2ec1592f82510a74d00c40791d93b20aa4e24f100000148b00a0043bd1d83352b649d00238c00f0060163130001f122a0740713e70031d98515ed34c01148a0073b13a801547f03201a04203801c01e0030100a725136f4d00000040008de2c814b2915ea5ec5f05f45f65fa2293b89d22f64d40770140691ae4db21b02102b12e2433a14452e554653b03201a06c04007b3ad06126901133e3b10073c911148f3010220390203cb0c73340a93d047c2251c924e57357657757e00300000148b00a3bd2b60024d00040160001f122a0740715cd0032c817c17e3dc0db2f681105b04f13313228b17121f5a20070fd0540270220390200c70a954d2251c924e3b208a10a0c00030000044e20cb15907106e2ec0c40aa3bd2b60020160001f122a0740713e70032c93b2caf0740530f83272c409a4d417f34b2953001a702a34d07023d05201403e18b3fa3fb0a402102b12e1670860871fc4fc2d22d12e83d40640a90c7,
0x11eb22b0dc3038092203ba1952e024b01200500100d03624e0191c901d22504c54d29f00000922b0db44643c44a43a2e0a2624b4d20301310000091be45943a07524bacf08630b0700003cf0a733922843b2c7acf08630b07024b3672264d213103030300104c00d0c72e23cf4450761110172d254d2e721a2c70470ae1120122c821941220329f0000091ee1f21e81f01ea21abbe0f21030960430020090133b42e038437630320347844603c1463893a10231b23cf4450760ae03624e0191c901d22502e35c04c54d00500d0000091ed0db0a722b074303beb2f317a00500148b00d0001f41ed5f95fd5ff73b0dc5f422b074338303ae207e0003cf0dc2272e2a680d60960950093d801d0190360483890005f95fd5ff73b0dc5f40741ba0721be1bc1b822b2f380e10417a0782ac3201b74ed48b21a2f30192e844a2d202801700100511104d07a08502d00d0760c744507e2e624f3d23cf2913580e82030120ae0470ec29f0000090aa1ed2280da21aa4b0502263551db21a0340010001f40aa1ed73e0a694a43a1ba07521aa1e0450503903550023eb01320301200529f0000090aa1ed0a694a43a1bb2f3bd832000148b00094a44643c44a44d44f4490741ba2e08e82e42e62d12430ef1fb0005c35c40ab2c8a8b08a25005b0b72692f91b90983924a84a70cc07b0933443a401a04206c3c754647853b0073a144644530102303c0765a21110fd0170272d202054d2252e71c924e0e82c70ae1461b204711220300300005f0000091ee1f21e81f01ea2290aa2c78021693913120392e82d20170071112fa3a80763fc03201a04244503801c01e24f3d23d13cf3ce2913580ae04711220300300005f0000091ee1f21e81f01ea2290aa0dd2c7c9d4a100051329f88529e35810c0e803412254d1db2b121a36717a0010001f41ed94a73e0751ba33821aa9e04c10c0301224d22b136717a00100094a6091f473e0753381ba1ed21a9123834100001f41ee1f21e81f05c5219c1215e3820ef1d81fb2320008de41347f1f44800ab1ecacd05030303035d4d237828d0f921a2c82c72191eb2432e503213137d0453350072cf53844a0222d20392d138c39049d3013cc54e3d52252e71c92e400f0020060e80f100c0fd35837c2e001e31400300000100a05f0002262290753cf3391ebd402a029f2f323238003b02f1a818e2b33081ec1eb1ea1db05003424b13807000100a20313100091407533940547f41748341948548f4700093ec4806f81eb91205605c0b20f50973960a40721c83ab35500033940547f48348548f4701f43ec48071670a70c0aa38087034220a31400100a05f0002262290753cf3394043148fd51a2e000333901036f4d000005f0002292c840537cb3538c32c49d00f00200606001611204b05605c0240973960a435503b02f0501a818e0302b330826635d3ab2432e503204006133c3b12343424b000733a3033010fd39d3fc00000344a2d22d102203902701e05f54d3d52252e71c92e40c72400852192c72c821a19528d0f90000753cf3396f92265ea3428140211223552b10501cb03029d4d200100b0000753391ba2290aa4801bc35d8512c22381f81710cd04f33c02222503a35c0030100fd02754d00005f0000db2292c003b2c82c633cbbc03201a01c24f3d229100005f00022918403b0dd3418141223522b21693410c707e0122bf11149d4044ff30300241a19f3330100000033782662264d203005024008621a2c82c721907028d2de2cf24c3580e800100b00022a1ba3390750da240cf72a801007e2260c71db01e03420a00022a1ba1be0755ea43a2debbe2de0023b30b406d07e04a0c701e2cd39d3033550863583d224f2cf24c1ea1eb1ec24000022a3390750dd7166f92408f01110b60003397160a60aa355aff12608c3b500007547003c8de3ce0080ab2de8e854e24c2812ce00043b45836f209b722c521327317316606807f09c0ba1070eb06f1120dc07904701b35501703111102101429e3ab47b2d210c2434463a02cf2d14442282e653c35924c3d41300e84b002030120935d2de1f90430092551d502c01f2d71b34d400500a2bf51a4f733549d00238c00f0062500c505b3801a40073b000317b1aa1ca32236f5a2000010000,
0x14832c8169ad13d43ab02016912f00200c39100006718c3fc2432e63832cf24c11f01c29101a3d203224f0000090390dd1f017c2290a512f8111020ea0af05703a0223d647a33444a0493aa10821a3ab2d13d40202db3b133a2d02922432e63832cf24c01c2910f72930383ce06c2e30423d101a3d203224f37301536f3fc00006718c11f0000090390dd1f017c2290a52c839192305023c1c829a0f653d32108004512f39000200c39120b0b60d00b31e511207d0ae0bb10502402302b07607c05807211124132c02d04803520300a01536f3fc00006718c2c83ce3d13d22d02923a03594453cf3a13d32432e63832cf24c0e831401211f29f00000903906f1ba22b241af90b733200206f09d29a02553d0802db3b133a01536f3fc0000353ce0483d102d3d204b0b30582d02922060ad04444453a1970cf03c44653c0d002320b1e502b3a13d31120bb07c3a035907d0242432e610507232c2c800a06718c2030ae0764453cf1112413832cf24c0e831401211f29f00000903906f1ba22b2c839192f0bd14e0830c633206210605b1f11500c522b1cd08b2f91ae0020b748f57757657301607311c21a0660313ab2d13d40363442412ac0003fc2d02923a13d32432e63832cf24c0e811f32c3140122c800a06718c20329f00000903906f1ba22b0a524195c15708c2030000094044700ab383a9a13723c12304c54f53824132104539000200c38301536f3fc00011f0353ce0483d102d3d232c00a06718c2032ac0e82c831401229f00000903906f1ba22b4490a50aa2419ae57056f56d56821a0f524119f0a60f03440000091e80a53380aa3ec42248f241af90b733200206f09d29a3833b101536f3fc00011f0353ce0483d102d3d232c00a06718c2030252ac0e82c831401229f00000903906f1ba22b4490a50aa2c83839ae48f4e34b20e20fa21a0170333832d22e80190d43800740943820d105404e20334400000903906f0dd22b1e86d10a53380aa2c8301383bf40be33200219e1241ae35257056f56d5683b101536f3fc00006718c11f0000090390a53380aa2c83361ef38385120f20e01033a01536f3fc00011f06718c0000392c82c669f382ae82d20190330d40db07400006f0dd22b0a530133741638085116c1b90002ca2c82c02c6698361a191991571fb2322030000094144801e80ab35385543143015415329a0d614234510b02504100094a06f0741ba4404444463002fe44929a8552142f029b0e459026800104148b01f02910b02500094a06f0741ba4463002fe4491b23459ae3613de58258158057f0003380aa1f334480e2562572294ed2ac44a1113aa05808c08e0f300500148b2cf24c2d02920e80001f494a0741ba0da22b1e932cbd801d0190360c707e3453012251c924e0000013fc11f48b2c800a06718c28c0003cf03906f1ba0db314cd414c1db28c02600111f48b2c800a06718c00003906f43b28ca8d02620a00100a06718c11f00003906f0752c8da236f24511f00006718c00003940511fcb329711f00318c00003903d18cd4f5383530a63fc11101e0720c72cf07e24c3580e829548f1d81050120f504539000201629f0000091f122a295a430242e506003232c04006133c3b132101e0073223cc30136f2cf5a20720fd1110270a60c75380a254e54d1d81050120030000040f504539000201629f0000091f122a0db29588a28b0b725005b2f92694a53f109216c1b94540820cc07b2e90073015a20fd00045d01a05f3880270200c747747d54654d24e2e21303d34443a03a104407c02311131429505c1470f40bb21a2c821941220301229f0000091ee1f21e81f021a80216900c31203203905f0c707e2e824f3580e82e72d201720301229f0000091ee1f05c622a0a53148a800e0751b70090342951db3ee1cc2a249c31402e3d60193342e80492d211147b07c04d02d3a007a2cf08524f3d235929124c35830300100500d2030bb1830000091f21f00aa1eb22b295b9004500221e0131ef24b05035558b01200500100d11129f0000090aa22b43a43c44644a0a644d453339314acf3cc0860850702e03843764740352bb47747d3894443a03a104407c02311101704c01d2d201954d2252e71c90e82030bb0f414705c00d0000090aa,
0x1a9a09d2270040001ba94a06f44044444607444991512f8bf2681654e70f81641f42d72501ca1aa2022011f133222b12f0e512529758600107e35801207a29102d3d248b00d01f02910b02529f0000091ba33822b06f0a51f00dd07432c32e3303327084491842c818612599006f19e0b70be2f93f40e50000091ba36a1f02267086d11842c814e14c12f97b3311700b851a12509938004e1ae29a12409d1f10024ab0a200d07a2910353ce0483d102d3d201f02910b02536f0033390102970000091ba33822b06f0a50dd07432c32e3303327084491842c818614f1259650bf0f82681634e70840cc33e36106104000733a01500148b0030100000381ba94a06f43c4460741b82fc2c89145483db301417414404125c9c1053440721af2cf11112f30b2592782b63362200090021951310131250a200500a06718c20301229f0000090390a2a3100920a33330b1194122672cf0d50ef38315723216101d0c753844a2d22d130154e3d52252e72e42e20e812520301200001000500100a06718c3fc11f0a229f0000090391ba1259e52430463400730b70be2f93f41bb3321203b100930b3210302cf19f1c81844d20721ae0020f525810548f57e57757657301616121e1af11120300500100a01536f0a22d12e453854e58604c0c730100006718c3fc11f2e201254d12f0e812529f0000090391ba0aa16192107a0090bf3cd03000e2d04d22562572293aa3ed00500144a3d504c54d0001f494a06e1ba0db22b0aa3381e921eae002d2c738437637701229f0000090db22822b0a73391af80e0b11041170de09a1e118936928716121e2a61af2f90b724100200c1e502c05a04302a00904d0302e54d22430463ef3ab57056f56d56806321a34420300500100a0a22d12e40191c901d22502e35c04c0c730100006718c3fc11f2e201254d11112f0e812529f0000090391ba0aa1f01e833816188b1ae0541e808a00003933832c32e3303327072c93dc24180e1040d80a809a0ff0740ca0941720c01291613d71af0191c902e35c0090304d200104c0c73010003fc11f2e201254d0e812500500a06718c0a200c29f0000090391ba1bc1b82c930114d21eb323f42a509d0be3693131e508b1ae21e3b101536f0191c901d22502e35c05a02a02c04304d2e50090304d200104c0c73010003fc11f2e201254d0e812500500a06718c0a229f0000090391ba33832c32e3303321bc70773f2c81e5af90b73320021e81243b101536f3fc00006718c11f0000090397072c833521e84f37a0570ca0b50ff0de0a80b100e10411709a0740943820d105400000100a06718c3fc11f0000391ba44d44f4531bc0711b82c83014131e584f37a0570bc0c808021a0f50560630490280660a600006718c3fc11f2d12e444a3d533447c53854e0000090390db0a512fb900450020f50160000095d31f10f5b200140522401e511207d4db0ae0bb08e02402102b07607c08705811112f3011250c72951ad3832433a14453a02d02cf07e2e63d33cf35929224c35820301200000a06718c3fc11f0a229f0000090391ba0dd125b2020a04d02d07a0850013582913d224f00094a40406e1ba0dd22b1ada0b11229e07d0ae0bb08e0fc02407607c0580d42e811138307403912f2434453a02d02cf4431252e63cf35929224c3210e80273010c72950a204c24121e0453900024d40131ad28c2c820301200500a01536f3fc00006718c11f29f00000903906f0a2a0b1e511207d0ae0bb08e10502402b07607c0580721112413835382433a14453a02d02cf54f2e63d33cf35929224c0e854d20311f4d42c821e04539000201328c0121ad00500a06718c29f00000903906f608241b4449c0f50500a60f00001f494a1bb3ec45848f0aa0a52418552554964874862d72961ad1692d218120b1e511207d0ae0bb08e02402b07607c05811112f01c0c71252952413832433a14453a02d02cf07e2e63d33cf35929229124c3580e831420301204101536f3fc00011f48b2c800a06718c29f00000903906f1ba1ad81b0463b92d102f3d44c30200803664432db3b100133a01536f3fc00011f48b2c800a06718c2cf24c01c2910f72930383ce06c2e30423d101a3d203224f20b00003906f1ba0dd17c2290a71f3339,
0x137d00200c00000907407141741918403b2c91619ef02d38437637700b03624e0191c902e35c0001ba33922b0740db0a71258e53d80304d20fc16028116e17529e00100a05f0c754e3d52e72e42e20e80e72950b734401229f0000091ba0aa3380b78073a82fa3fc00000303201a04203801c01e05f0c707e24f3d23d13ce2913580120a229f00000922a0dd0e7b6905305a02a10c2f604006133c09d00c0be0022a53222b636f1ed0fc1600090075a229e0050fd00a00000302705f0c754d47c3d52e72e20e80120a229f0000091ba33822a06e0740dc0e5ae504d24302a34005a0b70be3692f93f422033222b0e706b12b36f0075a21bb2cb0fd1202c319f0091c803453802e01d0192d108554e35c2251c92e43cc2e20e82cf0000031f11db0721ae0040020f525810548f57e5775765730160e511120a12500100558600d2030120a229f0000091ba0aa33822b0b7c4647803c2f309f3a13a60234a908d0623f43693be0be14d18c1610a200557357657757e0021840f500324e0191c901d22502e35c0341db25820300100d1bb1200853cc2cf0721050e801236f00000401629f0000091ba33822b0a71f10dc07170818403b2c90e78e51cd05a02a04d2e52430093ab03021a04c02e01d0192d121e54d35c2251c92e40e81f14d217520334400500100d1250000091ba0aa33822b1f00e58e75a20e50001ba0aa33822b0091f09140e5b6909d2270040001ba94a44d44f4530740712fc9151cd9ae1382c90862cf30b12014d1cd16104527839000200c0e536f0000030120a258711120a0191c901d22502e35c56856d56f57005a02a04d2e52433ab21a21e2032d12e400903004c54d0e81f14d217534400100500d12529f0000091ba0aa33822b1f01849140e5b0b2cf1200861bb1383690e60003cf1ba1f294a36c0a71bc44d44f4530740712fc9142284053001cdb6e07a43a21d1a71ae0f82201641f42d72501ca1aa2022011503323d71cd2340e52312e201256856d56f57004606311120a02a02c04304d2e52433ab21a21e2032d12e400903004c54d0e81f14d217534400100500d12500029f0000091ba0aa33822b1f01849142c80e5b6a1e80c10b70be2f93f40e50000091ba1f02267076d21842c814e14c234a023311640b822b22008b1ae3132f61240be0022a50a200d04d2e50e836f00000000933822b0a70dc07432c32e33033207170773f1849142c814f231b610610cc0403220070030100000389145482c841441003e22bb893a106902b0770bd00022b0a70dc071301337411220d4e5380e80a61f10f525820a20300d1250000091ba0aa33822b0a520a86306621a2d121e2e40e81f117520334400d1250000091ba0aa33822b0a51f020a8340090853113580051db00100d0001ba22b06e1bc0dd1f1a1a3ef3ed2030000093381f294a1f01bd175a1a07d08e1050240580721111252432d02cf2e629224c0e81e501234429f0000091ba0aa33822b06f1258400610992ef06a0110602510a70be0c43f43323b100733a1610fd36f3493fc2d41382440000031841750721ae0040020f510548f57e5775765730161250120a22cf24c2432e60e81e529f0000091ba0aa33822b06f0a5125c8b0fe3d802901d0190362251c924e00100d0001ba22b06f0db1e594d5e24651db03420a1250853580e800100d0000091ba0aa33822b06f0a51f00da1258e75a212512f0363d42d13523ab57056f56d56821a32c20334400d0353ce0483d102d3d22432e60e80000091ba0aa33822b06f0a51f00da0741258bf2681650e42110e11503be1cd18c2f90070b70d306f2fe09929a2d70e61e501e16104539000200c12536f0a258700135807a29148b02501f02900300012f02d3d20483d10353ce00d0000091ba3381f222b06f0a51f00dd07432c32e330332708449184125b311ab0b80071e504e0a210b2c023401229f0000091ba33894a06f43c44607432c32e3303327086d11b803c1861842c93011e59650f80bf24626811a4e71500cc1cd0893f43be0be18c00148b00200c0000091ba33894a06f43c44607432c32e3303327081b82fc2c930103b1e58991ae04019e09100033832c32e3303327082c903b3df18cb2101534900003803c1845482c93ec404161,
0x18e50e71500000091ba33806e0740e5cff0105180df21a2670d50ef5382d100c54e2e40020e82591f100948b00500d2321570b70000091ba06e07422b150bd803b02f36c03703311120d00915048b1eb44a2d20c73d52e72e20e80e71bb00100500b0b701229f0000091ba0aa0b7a632550532500dd01108d02c23614120d14000e15109318d08248e0d80d70b104203801c07509b4784773cd03f03b4464442d00a509703c0443aa1080561070eb21a04b01402402100129544a3d533447c03a35c48b5a20070fd02754d00000305f0a20091501eb00500b0b73ab2432e50321610c72e20122d12e40e80e71bb29f0000091ba0aa0a720d80237d00c33c0610400391c90222250070030a232236f5a20fd02754d0e800005f0c72e20e701229f00000922a414161b6905305a02a01406a04b11203f03b05604705c02f0590370280170331111503ab2432f604006109d0be1840022a51612b620300b2952d12e42d22e744a3d533447c1eb0b70391c902222503a35c5a20070fd02754d0e800000305f0c72e20e70121bb0a229f0000091ba0aa07115081114114009308231a04203836947847703f03b4464442d00a509703c0443aa1080561070eb05305a21a02a04b01402402129544a3d533447c3b11504a209d0023ab2432f60400611841615a203a35c0222250391c90070fd02754d00000305f0a20be2a52b600b1eb0c70b72e20122d12e40e80e71bb29f0000091ba0aa0710a7150a1a07d1050240722722432cf1112e624c2ac32c0e81e51bb20a2312030120a200100b0b729f0000091ba0aa22b1bba1a07d08e0240582432d02e62920f52720e81c835554d05004c0a20b60000090aa33922b458231b495a23782661792264d228d03024b0a20000091ba1be07545920aa1a0f51bb5320560470630a60280170661111250fb0e20fa11c1bf1be13944a01d2d20192d10363d52252e71c92e424e3030e81f100948b0b600500b0b70000091ba0aa22b06e0741bbb6905305a02a09d52b00204b2c30400611841610075a20fd0bc0c81180f60a200b0191c901d22502e35c0172d22e702844a3d504933447c0030000000091ba33922b0740710db0a55d39141f31bb8512c22381f81710cd04f33e01032236f5a200000091441741941d03e03b2c82c6184ac3]

def c_S2 : List Nat := [
0x14145482c803803e1508e527c27b0880a344644447847704803509546d0d600500d01d22512400022b0740710db0a73353dd3da1b31508111020ea0af0570ca0b50ff0de0a80b10a209a0743b144301510411f36f0000001ba1be0711bc44d44f4531b89143011842c8039131c5011b0610d142b1ab2fe0d30070be0b74f733538c00f00600c0030000101cd05a02e35c01d2250191c90e831100148b00d05302a29f0120001ba33822b07407132c32e3303320a770744a3011842c90be93337115207409a0a211710408b1ae0be24102c0430001cd05a02a02e35c01d2250191c90e831100148b00d0001ba33822b07407132c32e3303320a770744a3011842c90390beb7a0ca0b50ff0de0a80b100007144f45318630118403941317c1b31178a20a809a0ff0740ca0941720c012911e0aa14b0c403d2f831c06e3373380710080f50e500600200f5a33bd00c0120001ba1be0711bc44d4531b83012c90393dd3da3d810580e0d80d70b10ff0de0ca0b50af0570cd04f0001ba1be0711bc44f4531b830103917d104ac527b4e20a31294441724770c00ca0350940ff0b90740d80ce09a00e0a21150d609504847844608827c1040be0191c902e35c0e831100148b00d02c0430023bd00c0120001ba22b0740710a744a3011842c90393dd3350be83d14b06e31f11e0715490080f510a1a50c00b50940de0740d709a00e0a20ce46d0b90354774440a327b0e50050191c901d2250e831100148b00d00600f5a33bd00c0120001ba22b0740710a71b83012c90393dd3353da3d81048181ff38d4221f04ae0023bd0120008de3da3d80050f58c41590aa0cb0080e709113d06b26912910a04f1721a505727c0ca0b50880ff0de4460a80b14781d22f33893a102b0e319d08900524e02c0430001cd05a02e35c01d2250191c90e805302a0060023bd00c0be31100148b00d0120001ba22b0740710a744a3011842c90393353db0bea0838e05d45705e0120008de3d83e73de0050e7ba102b38919d06912807734600022b0710dc0a73012c90393354110bec770354441660a30da18a35f2201ae0b70e800033822b0710dc32c32e3303320a77079143014142c903b0b7b890693a107702b0cc19d0890e50be0b71e80e800c00022b0710dc0a77073012c903b3350b7b722c50120008de3dd3d43d83da0e58484781734460d208815127c0d900022b0710db0a73012c903b3353d90be8354771664440da0a318d27b13600022b0710db0a73012c903b3353d50b780e1041170001ba1be1bc1b81b25910a2abf0120003ec04594d3834652cf08524c3580e854d04c1fa0092591750a21804d400504500a3900040021951310130b701229f0000090129440753d703f3f40a50be10810321a0dd04b0140240213ab2432e50323342d10c747c2e40532e20e83551610e72950502310e51fa0090a20120054d400a0041311800453900020130b729f0000090aa0a2acf24c0720e811154d3ec04c1ae29510548f57e57757657349c3442030124d41fa0090a213100500a0041800453900020130b729f0000090aa3380e598437d0bc0c811821a0f50560630a60490280170661111af0e50610400075a20fd13757153804c33444a2d22d154e54d47c3d52e72e42c32783362b60a20030004d400a0041311800453900020130b70000090aa0710a29ae2f748f57e57757657349c3442034d400a0040131310b70000090aa0713380e59382a034207e21a1ad3583e30e81ea54d05004c20a1500e51eb00100d1751572320b701229f0000091ba0b78d61541bb0d21eb48b23c12320a04504c39054f00253800c0d53391193ac36f5a80075a20100000032072b71fe0df35321a0f324a47008c38324304d3a102d4460482cf2e624f3d33d253c3d124c0e81e52030a223215700100d1750b70000091ba06f1eb88d2632d73313ae1ec2d13d403629a0353ce0483d102d3d22432e60e81e500048b00d0001f41ba0ab22b06f91418403b8de0742fe3001eba6802c0e40dd0770530001ba1be06f44644a4154111bc1b23011bba1a15e2670ef0202d10c72e424e2e20e80e701223215729f0000090ab22a1758d511953817522f54f1f10e854d04c24820a00100d1570b70e50000091ba33806e22b0e5,
0x10ca0b50480ff0de0950a80b10d601d22502e35c0060020043bd0163fc11f01200022b0710db1f10a73012c903917c03e3de1b31ea91204705c0171111cd4b03442d22e70e80000aa1ba33822b0740dc4591e81ee1f01cdaf34783a144602303c17a1b21461121cd00500148b00d24e1c92250e80001f41ba3381f222b0740dc4591e81ee1f00a71cdc740352bb47747d4443a004407c0f40bb00d0191c901d2250001f433822b0db4590a71eb1cd8e608b0270b80fd1ad3312d72dd0be0001cd02c05a04302a04d0462e51112430663ab57056f56d56806334458754d2d12e40191c901d22502e35c0e831100148b00d0000aa1ba33822b0740711ef1ad80e1150ce09546d0b90480354784774464440880a312a18a0930820980921ea0e61af0071ad15032234458700502c04300336931336f2dd0be04611106606357056f56d5680001cd05a02a04d2e52433ab2d12e402e35c01d2250191c90e831100148b00d0000aa1ba33822b0740711ef03e1ad82b3a10bd38907b1d22693663110002dd00100d2d702c0430001ba22b0711bc0a744a91430003b33717c1ea86104033c0320000db5fa2c02c803b2291af83d13514b11e0081af1ff19313b0180af2892d50b00a719b0cd2fc2fb2690e33cb3a13891d21ad0943823610d105408b0e61a23015872d22e701d2250102fe2d700200f5a33bd09d32236f2dd00018919528502c04302e35c0191c90e831100100d0120000aa1ba1f222b0711bc0a770744a9143002ff3de03e2c80391adadb12a18a0880a344644414e47847736e04803507a1731661a72132732111f01a018009d32236f0000000aa22b0710db0a79141842ff3de03e2c83e141433741341040840c71051951d0051afb8f16d1e119b0ff0de3660a80b13bd09d0450120000711bc44f4539143001841822ff2c02c83e10391b31ad9c00081140aa0180c416d0b00a70ff3660a80a243509a2dd2d70023bd09d0120001ba1be0711bc44d4531b89143002ff0062c86d419591509500e0480ce4780b944603508847712a4440930a309818a26935f07b0bd17502b1893a109a3890a21d21611a30071501863445870191c90e83110032fe2d702c0432dd00100d00009d2850000aa1ba33822b0711bc32c32e3303320a770744a9143002ff3de03e2c9150c7844604208815127c0d915719d1e80e61ae0003381f236c1bc0db32c32e3303320a77079143008de0062c903b3e1704336175df43660001bc9143001841822ff2c903b1b316183d13514b06e11e07100818017513b0af0cd0841610bd02b1893a109a3890a21d21500e63012413445870191c90e83110002dd00100d2d702c04328500f5a33bd09d0120000aa1ba33822b0711bc32c32e3303320a770744a9143002ff3de2c90391508182eb2ec11305d1ee05e0023bd0120003de8de3e13d0005180b6e07a14e1a716221111a0000aa22b0712ff2c903933754b7103d117583d1352bc06e11e2820710081612894b901114116f12a0884464780481732130d91570890e326928500f5a33bd09d01200022b0710db0a71861841822ff3de2c90393dd3373e141017c16183d42705d33d1ce05e0001861841823de29228a2c90394103da40e40c00516183d14b31c06e11e3380710080f50e500f5a33bd0120008de0063dd3e13da3d81579590c40cb0aa0080e70d916f12a08844647816d1e10480980ff0de0953660a80b10d601d22502e35c2850023bd09d01200022b0711bc0db0a79143001841822ff3de2c90393371b315087417009a2ae0a22860a81e00ff03d0ca31e26b2d92844bc00851c10e2605a33f40d33bd00f0020065a20ab0be05302c0431cd05a02a02e35c01d2250191c90e831100148b00d0120001ba33822b07407132c32e3303320a770744a3010be8b10a20de09a0b50741a617026117b2fe0d31501310be36f02c0430001cd05a02e35c01d2250191c90e831100148b00d05302a0001ba33822b07407132c32e3303320a770744a3011840be8e527c27b0880a34464444784770480351731660d20da09308209809233e07409a0a215019d02b3a13891e81240691ae06107722004022b0070191c90e831100148b00d0030001ba33822b07407132c32e3303320a77071b8914301,
0x10391918b04430180db2ec1140a405d1c007905e16c2d22e70e83110023bd0162dd48b00100d11f0120001ba22b0740711f13370a73002c83de0390051ea80816c1910790a40db0943822d22e733447c0e83110060162dd48b00100d0120001ba22b0740711f13370a73002c83de0392c619184d3132e524302406000d00033822b0740710db1f10a73003df1b98a513b0813c44e24d10023bd3b101511f36f0000040160120004891f13370a71842c80392c63e1003191a6808d0bf3691210e107a0690963cd3892d03a10580231060621801050191c901d22502e35c0e831100148b00d0160001ba22b0740711f10a73003e13de00516cb234f123500815610501131333f17819124316c1b93051280d31eb2fe0271ab3570fd0be1ec58754d0e83110004f733538c00f0060100040162dd0b71ae48f57e57357757648b00100d01229f0000aa1ba33822b0740711f10a72c90be91b0734610461e90be0072d12e40e831100148b00d1ae48f57e5735775760030040161ea0000aa1ba33822b0740711f10a72c903e0be91b4500610d142b00068c2c92c71eca1f3d90c015721317304847806f4463180dc08808d01f12a1fa0931331410113661020cd1f813b0a51290811ec0081051eb06b12b0ed18c0990212432e504d0be00734458703624e0191c92d22e701d22544a3d502e35c33447c0e83111ad0060030002962dd0b71ae48f57e57357757648b00100d0040161ea0120000aa1ba33822b0740711f10a72c970703e0be80e5fb3693291c42b100125248b0001ba94a07407144d44f4539143002c944b3de1b21811b81fa97104f11d01109713313210a0a021f0cb0db1590a40c40c00790aa4e20023bd0000040160120004834851f13370a71842c903b1820033e71ecb6536626808d3690e10690963893a10230620191c901d22502e35c0e83110040162dd48b00100d0001ba22b0740711f10a73002c91823db1ebb893a10690230e10621050600242432e504d24d3a508d01f2532d73310081c115011b0730461e91ea1eb03624e2d12e40191c901d22502e35c33447c0e83110060000040162dd0b71ae48f57e57357757648b00100d0120000aa1ba33822b0740711f10a72c90391eab1808d0e12f30694783894463a103c02309f0620e71050081500600242432e504d0be24100524e1c92250062961eb33447c0e831101511f36f2dd0b71ae48f57e57357757648b00100d0000040160120000aa1ba33822b0740711f10a72c90397071eaaec0c406e0aa0710023bd0120008de3e73dd0031509500c136905a02a0191c901d22502e35c0e831100148b00d0000aa1ba33822b07407132c32e3303329140a73002c903e70744a0beb8f0810a00a509713b11d0790af0570a419b0cd04f0db2690940e33823610d10543b122b0b704e0dc01f2b11c41bc0600990240212432e504d0be3220fd36f41a3fc1ea22003624e2d22e744a3d533447c0e831100148b00d3bd0004040100040160450120001ba33822b0740711f13370a73010b7aec0c406e0aa0710081ec1eb05b0c52410070b733447c57357657757e0060023bd0032203fc0fd41a1ea0e84040100000040161e901204500033822b0710dc1f13370a73014143de4132c90b79730d204816f47809844626903c0e30d909f0890e739e00000401601200022b0710db1f10a73014101843de2c90391823e70051ec93b1720a51290810004891f13370a72c90393e61eb83d31d42705d33d05e00f5a33bd0120008de3de3da005105a2b1311050730461e902c0530be04302a2d12e40191c901d22502e35c57357657757e22036f3fc0fd41a1ea0e831100148b00d4040100000040160450001ba33822b0740711f13370a730144a0be80746110511b0030040160001ba22b0711bc1f10a730103e44a4123dd2c9105bcc2cf08508612013814d00022b0710db3370a73014051ea8084e239e1291720ca0ff0d800e11509504847844603c09f1050c00620940230743a109a3890a21d21ea09113d06b1c23313fc1c110411f0191c901d22502e35c0e831100100d0060023bd00000401605302a02c04311b0120001ba22b0711bc1f10a730144a4123dd2c90391059590c40cb0aa0080e709f03c10a44619c1a5478,
0x118704501229f0000aa1ba33822a07494a0712c90dc16cc712cb30f1ae09148f57e5775765730405221d333f10c2030070fd3010270c71fa2dd1ea1750011ad3444b029e00300000400c54d0e80000aa1ba33822a07494a0712c90dc0a71758c136918605a20302a0fc2e71603d51ed47c0001ba22a07494a1bc36f0712c90db30044a203b691613653663941121d31b21471b709602313c3a154606b3a912b2e533f10c0050fc2e71603d51ed47c0070fd02754d0033010c71fa29e2dd1ad00100000400c0e80120001f41ba3381f222a07494a0712c90dc0a71ee3001f044b1d3ba95460ed13c1a31d22fe1612d736902c05a04302a0fc2e71603d51ed47c0070fd02754d0033010c71fa2dd00100000400c0120001ba22a07494a1bc36f0712c90db30069c44a203b690c105a02a10c1092e52b50fc2e71603d51ed47c0120001ba07494a36f0718de0db3002271fa8db17035a2ae19f47e0fd00711704039502c05313a04302a02109110c24311b1092e51b90900640a92b50c71cd4b034400300000400c24e1c92252d20fc2e744a1603d53341ed47c0120000aa1ba33822a1be1bc36f0712c90db0a71ee3011ea93337115207409a0a21171c133106b3fc10413d11f0001ba1be1bc07118644d44f45330169b69d4141b803911782a05310c0ed2e53a91cd01200022a36f0718de0db3012291cd86907713c14954600036f0710db3012295f71cd82119e2431092e52b50120008de0db0a73352271b981113313221f15a0c006b1f717512b12800719d0be1ae0f10770bd0fd06902b14903a02203902002713c3a152e0c754633f2b53a93a22e52430463ab57056f56d56806334400600300000400c24e1c922535c54d2d12e40e80120000aa33822a1bc36f0712c90dc0a71ef175d4d04c0e80301f14d21ad0b700100d4b03440000aa1ba33806e22b0b79123672583ef3ed3ee0001f43381f294a1bd1adc1a5a83e027f03004c54d0e83580852a84f733538c1ba00400f00618700c00100d04529f0120001ba22b0752c9191a432652f604006118416c0070be06005e5a205d0fd38f00819f13b08111d0a00790db08b3d00f00590490370280170330311110b70000031ae3bd00400200648f57e5775765730161cd1ad53833444a2d22d121e54e47c3d52e72e41000e84d231148b0094b000500100d0450120000aa1ba33806e22b0740b7a432f606a04018c09100033894a07407132c32e3303320a53df5c503b2c916c84f37a05700018641341941d1840390be88b0b804633107322c0712d906e13b03d0a513514b08111e4e21fa1ea00816c1911b90be2dd0b72d12e433447c0e831100148b00d00600200f1ae48f57e5735775760000045a33bd0160120000aa1ba33822b0740711f10a70b78d32fe30517b2431702e50db04d0a41950795870191c92d22e701d22502e35c0062dd0270fd00000401654d0e831100148b00d0001ba22b0740711f13370a73002c803f3e01fa86f3180dc08d01f26858e1b70963663893643a105102b0610bd29804022b0990212432e504d1eb0cb0710e906e01803d19415813514b1f311e4e21ea3b100732200503624e0191c901d22502e35c0e831100200f0030105a33bd36f2dd48b00100d0000040160120001ba22b0740711f13370a73002c803800303e1ea80e0d70d80a80de0ff1e116d36902c05a04302a00148b0001ba94a07407144d44f4533003e63e244a1eb91d18409713b0a00a50cb0810e90aa0180c40b00a733e0610400990212432e504d1950db0a40790191c92d22e701d22544a3d502e35c33447c0e83110060020043bd0162dd48b00100d0120001ba22b0740711f13370a73002c800303e03b3e01ea98919536902c05a04302a00148b0001ba94a07407144d44f4530069143002c83e044a195b662682d708d3690e10690963890b03a10180232ec11406205d1c010505e16c0191c901d22502e35c0e83110020043bd0162dd48b00100d0120001ba22b0740711f10a73002c83de00516c83d13514b11e0790a406e0db0714d80081ea07304608b0400540610d11911a22fe3b101511f2d12e42d22e733447c0e831100600f5a33bd36f2dd48b00100d0000040160120001ba22b0740711f13370a73002c83de,
0x118736f00000400c1861cd17204e02501f02902d3d20483d10353ce07a2910e81e500100d01204529f0001ba06f22b1bc2c90a54491843353de30103e1729572cc0d90331510892d20d20cc2e858c1bb0190a81ef07507a2910483d102d3d204d24f0e81e50340261db00100d00600c0001ba06f22b1bc2c90a544933530141503b3dd1b44531eba1d0591503340083d610502e0890750cc0d81bb00e0d746d09b0050353ce02d3d204d24f0e81e50340261db00100d00600c0120001ba06f22b1bc2c90a51b83353de30141503b3dd44f1eaafe1ab0d30071b90030000041ec4f733538c00f00600c1ba18704501229f0001ba06f1be1bc43c4404444462c94491843010384141cdba80d20da0f81541531650d61420bf1b920519506b12b00001f0290001ba06f1be1bc43c44044444691444918430141403b1b98da35f1530770ce0e400e2680001ba06f1be1bc4404469141b830141403b1b61b21b9a6909807b0930770d20e458c2680d80a801f0290001ba06f1be1bc44444618644918430103b1825971958192e80d42d20740330942cc0c038f05d05e00815021d0593343d602e17223f03744a47a01d17505b08a0c505400500100d0353ce02d3d20e81e500600c0450120001ba06f22b1bc2c90a51b81843353de3014130391728891050e30080771502690e41290cd2681720af0a80ca07512d00600000400c0120001ba06f1be1bc4462c91b81843de3010393dd1824531729363631f60890da1400e31530112690770ce10a0ea04f0e400e1a50572680d70b546d09b12c0340261db00000400c0120001ba06f0721be1bc4404462c91b81843010393dd18244f175a9a06f04e0250363d42d10460542410072fa3a83fc07308a0990bd12a18a14e1380e51ae06209f09e48f11207d13a0ae23e0bb2791bd02402102302b03c08807612e0440a307c1670870862cf24c2d02923a03590353ce44453a4453cf0483d144653c02d3d23a13d32432e60e832c0340261db1ad3440011e50b700d4b000300000400c0000aa1ba33822b2c90a716ca090300344d21db16c29e1ad00100a05f0b74b03440000aa1ba33806e0b78c704a05f00400022a91505f86104018426500705e0be3c924305d13b11d0db08b2e500838f1ae1d30061d90810a007948f0164d00000031125320fb05604705c0e20fa06311c05904903702801703306603111119533444a2d22d147c3d52e72e416c0e817500929e0054b03440b70120450000aa1ba33806e07494a16cb9509913a0212430ed2e51af00733a0be0fd00000337c03a02202002705f0c704a1240ab1951ea4b034429e16c24e22535c54d2d22e744a3d533447c0e80000aa1ba33822a07494a0710dc0a71958e90180cb1941581eb1f34e20081cd3950990ed0c10c72d71953691fa1b902c05a13a04302a02110c2432e54d01d33bd0040020060011ad3444b02d20fc2e744a1603d53341ed47c29e0120000aa1ba33822a07494a0710db2c80a71ee8de195c8e26901c07b3cd2a12d03a108702b43a19d18010503a35c0070fd02754d00330100000400022a0db0a78de1843e11822293de3350051cd9700db17b35a2fe19f0d30fd2033951b90c71310531cd4b03442d20fc2e744a1603d53341ed47c0004d000402a13a02124302c04310c2e51d30000aa1ba33822a1be1bc36f0710db2c80a71ee8de3011b9a640a43f70db2a133e13c0610690400772ee00722b51a3222d22e700336f0004d03390100040084e200200629838f06535c0902250640c71cd1c93bd05302a10c2e51d30120450001f422a36f0710db2c80a78de30103833703e2039af00733a0be0fd0003af37c03a02202708b17733f0c71ae04a1240ab1d33a22e52430463ab57056f56d56806322535c54d2d12e40e80000aa33822a36f0dc2c80a71ef1ea9af00733a0fd30137c0270c74d00000032b500454d01200022a0db2c85fa8de1d3b2010c13c3302e63d32920001ba06e07494a36f0dd1758070be16c0600f105e40d05d32620f20e13b11d08b38f2c12370081ae0810a00793d048f1120fb05604705c0e20fa06311c05904903702801703306603111117533444a2d22d147c3d52e72e40e84b03440023bd0030000041ec4f733538c00f00600c1ba,
0x100e3346002a21fa11232e0fb0ec20a03702844a47a01d2090e832c0340261db1ad3440011e50b700d4b011116c1ea2030000aa1ba33822b2c93013343361b82079ae57e5775765730003383343361f120397203610e3d40082d110d03132d2071ad00d3444b00e81e50b70063f42f93bd00200c11116c0120000aa1ba33822b2c9184301335172c7a44a01d03712c11d0b505704f37108b20d1331523802030e81e50b700000400c11116c0000aa1ba33822b2c91843010391528363d40252d104e0311e900006f22b0dd0a530133770620d9ae5775765731121cc17a20901d47a44a20a20711c0312d13d40362030e832c0340261db1ad3440011e50b700d4b011116c1ea0000aa1ba33822b2c91843010393362039125585761ae32e0fb0ec0370284b03440000aa3381e80a51ee33633233448520a9fa4e30470e23340170333d62d202e2e80750190d807800e0a20d746d09b0050353ce0e832c0340261db1ad0011e500d0001f41ba3381f206f22b0a51ee3363341b844f2099121cc17a20701d47a44a19d1e848f44453a3a13d30e832c0340261db1ad3440011e50b700d4b000c11116c1ea0000aa1ba33822b2c930170733520799d0ec0370280000aa1f247647c1e88de0a51ee3353dd48519d8172d20472e811201949a07800e0a20d746d09b0050353ce0e832c0340261db1ad0011e500d0001f41ba3381f206f22b0a51ee3013351f01b844f2079ae57e5761122a200e0d80a807502e3d63341fa19d32e0fb0ec03702844a47a01d17505b08a0c505404e01f0250290050353ce44453a02d3d23a13d30e832c0340261db1ad3440011e50b700d4b000c11116c1ea0000aa1ba33822b2c9184301039336449203d7e1ae1124421830590490001f43381f21e80a51ee3361ec32c3303344891fab6319d27b0830ba1470f411223f48f4b00120000aa1f247647c1e88de0a51ee3dd70d1ec33519d9641bb2fd0bf28316520c0f803d0d31f41df1de2603701f210e4f100810d25e0b804e2dd5a21ea0250363d42d13ab0011ad00d3444b007a29102d3d204d24f2432e60e81e50b700600f0043f42f90025a33bd00c0120000aa1ba33822b2c91ef1ea8111020ea04f1f817113b10a0590cb3340e93d601802e4532ec12d06e16d1290711500081050e10e426816118c0071fa11d03744a47a01d1ef11b0d306f2fe29a2d71320991ea0050353ce0483d102d3d20340261db1ad3444b000100d0060023bd00300000400c56856d56f57035211116c02501f0290363d42d13ab2432e60e81e50b70120000aa1ba33822b2c91ef1841ea9eb1c13312d701f0290363d42d13ab2432e60e81e50000000aa1ba06f22b1bc9140a51ef18433730069b5fe0391faa733631530e10ce0e400e2680d71e146d09b12c0340261db0120001ba06f0721be1bc4404468de1b82ff3dd44f1efae82d20193b23b93713660ea04f05741b11d03744a47a58700100d00007d0993522d701f0290363d42d13ab2432e60e81e50000aa1ba06f22b1bc9140a51ef1843373000394135fe1eb83744a11d47a05701d04f17501105b1331322410c51521e91cd38004e00500100d07a2910353ce0483d102d3d20e81e500000400c02501f0290001ba33806f22b1bc2c90a532c32e330332449184337414301132a0805d1ce05e00815021d0593343d602e1eb22e40322255d32b2c123f03744a41b47a01d1ea0070b834101a04206c02006f3310e629a2d717219e1ae5872e30353ce0483d102d3d20e81e50340261db00100d00600300000400c02501f0290360120001ba3381f206f22b1bc2c90a532c32e3303327085f91843361eadfc01100e48e0a803a0754eb00100d0030002d700400c01c2910e81e50001ba06f22b1bc2c91b81843002ff22903e17e1b44531eb8115f90ea04f00e0570d702246d09b41c0050353ce0e81e50340261db00100d0002d700400c0001ba06f22b1bc2c91b81843002ff22903944f1eab311ab0b817204e0000041ec4f733538c00f00600c1ba18702504501229f0001ba06f22b1bc2c90a54491843353de3011728d90e71510080d215015421d0d605900e3342053d63c102e1eb22e2221ea43827646455e48d22c26105b2fe1a300751a0034f733538c00f0061ba,
0x10bb2791bd02402102302b03c08807612e0440a307c1670870862cf24c2d02923a03590353ce44453a4453cf0483d144653c02d3d23a13d32432e60e832c0340261db1ad3440011e50b700d4b00f00000aa1ba33822b0a7132d4f53804c0f012319f1370fd2dd5a213220348f11216b1521ea11116c00000400c0e832c0340261db1ad3440011e50b700d4b00000aa1ba33822b2c90f0a6917218c00716a1050081502090b808b0312d13313d42550c10363180dd02908d02c01f1562072961323a13d304d24f0e800600300000400c20348f11216b15211116c1ea32c0340261db1ad0011e50b700d4b03440120000aa1ba33822b2c9184132bd602e33412d04916d08100006f22b0dd0a51f12ff3e620992a16f09c0d909f0e700815016d12d02e3d633405913b0af0cd09844653c00600c01200006f22b0dd2c90a51f13373dd2ff3de03917d18c8bd0e308308906200047c2c90a51f13370395553db1729861a310e2cb2c518c20916a0070b82fe3311561722d744453a3a13d30e81e50030000043f43bd00200c57657757e0120001ba33806f22b1bc2c90a51f13371843003dd1b815686f29a0250363d42d14fc00d0353ce0483d102d3d20e81e50001ba06f22b0740a61f13343003dc2078111781564032383261a62c111d0a003702844a47a01d1ef06f29a0250363d42d10070313ae08b0050353ce0483d102d3d20e81e50340261db00100d0033312d700000400c1720001ba06f22b1bc2c90a51f13371843001b8412156ae82d20190330780db0a23713660ea04f05711d03744a47a01d2071720e81e50340261db00100d3312d700000400c0001ba06f22b1bc2c90a53371843001b803917293b0af0590cd3340113d65f802e0550752522f00d800e0d732a1ef46d09b12c0050410353ce02d3d20e81e529608a0541723312d700000400c0340261db00100d0001ba06f22b1bc2c90a53371843001b803944f20786f29a0250363d42d111b0311c108b00d0353ce0483d102d3d20e81e50001ba06f22b0742c90a53373005570394121728780a20194ed2e844a2d202801717a0ec0470050e81e50340261db00100d0001f41ba33806f22b1bc0a51ed16b9521cc00d0001f41ba33806f22b1bc0a51eb1528192e81b72d216b47b0052cf24c3a035902d3d20e81e50340261db00100d0001f41ba33806f22b1bc0a51b81eb152b310b81ab00718c4fc2d12cb3d40530361120dd0291cc17a02c01f1320e20fa08b11c39f20d38020717215204d24f0e832c0340261db1ad3440011e50b700d4b00030000041ec4f733538c00f00600c1ba18711116c1ea04501229f0000aa1ba33822b2c918430113292a15109c0d909f37220900810516a18c44453a44653c3a13d300600c5730120003380dd2c90a533733232e3301f17083dd03b18c98a18d0ba13609e0004762c90a53371f103b3d52098bd0cc08308906200047c2c90a53371f103b3db16a95707948d0d901705b1512d20891950d22e80cc2211540190772051431150780e400e0a226813211216b22e00751a2223c927611d0fb0ec03702844a47a01d16a0483d102d3d232c0340261db1ad00100d0034f733538c00f0061ba18736f00000400c18808b20d0e81e504501229f0001f41ba3381f206f22b2c90a51ee1843010383371b81328081500e748d08105b04906001133406a0d91411400843d609915109308216302e1320d20da0f80752211541531650a817d0d61420bf07a2910353ce0483d12432e600600000400c11c0fa0e239f38018808b20d0e81e50120001ba33806f22b1bc2c90a518430133732c40403b1f11b313282e0753d60a833400e0492a218300100d0e81e50001f41ba33806f22b1bc0a51b81b41eb16b95048d08105b1120492c50110473341360920173d618d0822d216b16a08902e0da2e807b0cc07515301907700751a6010d80ce0780e43c900e0a22680d70b546d09b12c0050353ce02d3d232c0340261db1ad00100d0034f733538c00f0061ba18736f00000400c08b20d0e81e501204529f0001f41ba3381f206f22b2c90a51ee1843010383371b844f16a9121cc17a20720332c0340261db1ad3440011e50b700d4b01ea0000aa1ba33822b2c930133433620787502e0a83d6,
0x124f2432e60e80f001036f2dd15600017718c12416b15211113232c0340261db1ad3440011e50b700d4b00120000aa1ba33822b03919e8d105438208b0940310db2d10333d42d20362e81aa0192070781120a219e0e81ca3b101511f36f0001770f02dd15618c12416b15232c1111320340261db0011ad00d3444b01e50b70000aa1ba33822b0391b819e91d05703704f44a3664ed00500d17700022b0da1bc0740a53373001840391821b31ca8e10f50e421326858c36622e04f22205732b11d0a003702844a00847a15001d2091ef29a0050353ce0483d102d3d20e81e50340261db1772dd00100d0060160120001ba06f22b1bc0a53373000391821b81f13dd4491aaae80192d23b93b236644304f05711d03744a47a01d1ef06f09d29a0251720363d42d13ab07d5870052912932e324f0353ce0483d102d3d22432e60e81e50340261db1a22fe3b101511f36f2dd00100d0001770000aa1ba06f22b1bc2c80a53373000391b81ef19e8081b82d609c0ba0c612a18a14e09308216309809208433e0830610bd04022b0070b833117b4fc2d13d40530360dd02902c01f1b93bd00200601611219e15608b20d38036f4d000000322707a2912d02920353ce44453a0483d144653c02d3d23a13d304d24f0e80f018c12416b15211113232c0340261db1ad3440011e50b700d4b00120000aa1ba33822b3011569702501ca1aa17b0002c891441718317b80e14315b17d2211650070b833116a0030004d02271880001ba06f1be1bc43c44044444644a2c83014130381b81b9d8c0ce0bf1531650d20da0f809308216309809208416c1b90002270001ba06f1be1bc43c44044444644a30118418203b4491658071b90b80363313d416a0992d149b3523ab07a2910353ce0483d102d3d22432e60030004d022708b20d15618c12416b15232c0340261db1ad34400100d4b01111320f00e81e50b70000aa1ba33822b3011ef19e9ae57056f56d5681122034b03440000aa3381e81ea1ec33433618c8d138205409408b20d38000006f22b0dd2c80a530103933715694e50f1632110841653660bf2684e75120bd00722b0fd0993060e617218c2d729a15610b01f0250290363d419e2d136f3523ab1da4d000000311200432f48f1245872932e324f07a2910353ce0483d102d3d22432e60e832c0340261db0011e50f015216b1111321ad00d3440b74b00450000aa1ba33822b33512481517203237c36f4d00000005ec5ee5f05f25f45f65fa2c89145f92291729eb08b0e61720151a211f5872912932e336f2fe2d74d000000432d01d1ef06f29a15619e3520f00483d102501f0290363d42d13ab11248f15216b11113232c0340261db2432e612402d3d20353ce0e81e51ad3444b000100500d0b70000aa1ba33822b33503918cadb02001a04206c0380f701c32236f4d00000005ec5ee5f05f25f45f62c89145f941403e229172d8c0ce0bf1531650d20da0f809308248e09809216c5604fd0514fb4fa1a31b90073220b82fe33116a15604e00100d07a2910353ce0483d102d3d204d24f0e81e500301036f4d000000412402501f0290001ba06f22b1bc2c80a53353de4493011568111411400930820d20da1541530d61421bb07b2690001ba06f1be1bc44044444644a18618430118203b41517c16ca680bf0e41650770f81641f42501ca1aa2022010001ba06f1be1bc43c4462c89141b830118316a85933421d3d64e202e00812d10d0ca1563c416a2cc0332d22e80190d407409438205b0d10c50540e81e50064d00042f93bd0021240120001ba06f22b1bc2c80a53353de1b8301413039156b8f21d23f05903733444a3d647a02e01d12d12c0ca0b50af05719b0cd04f3bd32201511f36f4d000000412404501200006f22b0dd2c80a53353010393e117d16a85e05d00838f15023f21d03705944a3344ed3d626802e0e412d0770ca0e33c426900502d3d20340261db00100d00636132201511f36f4d00000100041242cc0332d22e80190d40740943820e81e50120450001ba06f22b1bc2c80a53353de1b83010392c61823dd17c156a9a06f04e0250363d42d104608b2db32207301536f0e50990bd12a21b18a27a14e1384d000006209f09e20348f01653211207d13a0ae23e,
0x11ba3381f206f22a3012c90a60a53341ee1e81b816b9cd3fc03201e0001ba06f1be1bc5ea5fa44043c4444463012c944903822917797520315b2cf14f0261db16b1430e81241ad00129e00a05f0001f41ba3381f206f22a3012c90a60a53341ee1e81b8039175bc613b3d416e00006f36f0dd30158d44816b96e3d402502004e2d302203947a2e844a2d202801734106c0ec0470c716b35b2e33fc0fd41a11f40401000005f0120450001f41f206f22a36f4700dd3010a51ee1e80391f015b80e14315b17d0001ba1be1bc1b858c14393b15f0c702217747a52916017505b0c54fc04e2d102528000524213013c3d30e812400100a05f3fc11f0001ba06f22a1bc36f3012c90a60a53341b80391f1337449175c1110a4721a55160002c90a50391f133748441917796e3d402502004e37148e3ad03a0393d62e83342d204906c01c47b1830c711235b0032912e33a03593fc0fd41a11f40401000005f0120450001f41f206f22a36f4700dd3010a51ee1e80391ec1f016b80e14315b17d3c613b2803d449b2d11ae3ab57056f56d5682432e60e812429e1ad3444b000100a05f00d0b71520000aa1ba3383010a51ef156dff39425625715615248f0b71ad00a05f00d3444b00000aa1ba3383010a533515280e22e3072223502762c602203953747a2e844944a2d202801760217a0ec0471121560c735b2cf14f0261db0e812429e1ad00100a05f0120001f41ba3381f206f22a3010a53351f01ee1e8156ac60393502e84493072d200e47b49a1cc2a22cf14f0261db3a03590e81240010001f41ba33806f94a1bc36f3013352291eb15680e14315b17d3c613b2803d42d16043ab2432e60e812429e1ad3444b000100a05f00d0b70000aa1ba3383013351ef152aa931b2912933ce3d13d224f0450000dd5f922713b8c70200a93d42d104605424107308a0070e50fd35f0990620bd09f41a09e18a02102302b03c1380440a320348f57e5775765730f00864b034400300040401005f44413044653c3a13d32432e60e800c0450000aa33822a4700da2c90a7132bd81600fc16e3d52e72e40001ba06f1be1bc36f0db12491207d0ae0f40eb0240760442434454442e63cf1300e80001f41f222a0a71f00da0f0a023311640b81aa12a0bd09c08309f0620e710500815020908b0731120310663ab2d13d40060c103609d0dd02931808d2f102c01f13b19e0002dd17715618c12416b1521111320f032c03424304d3a14460262e624f3d353c1db0e81ad0011e500d4b03440b70120000aa1ba33822b00d8982690933040073223b100336f0000002c891418403841341040e03e1aabf70790e120901729a2d21060362e80c63d401914e2d10780e42fa0310a22681a108b3662690b84911aa5a33bd20701611213b3312d72d02920353ce0483d102d3d20e80f02dd15600017718c12416b15211113232c0340261db1ad3440011e50b700d4b019e0120000aa1ba33822b1b813bb3b0080e51ee09f09e10609c0ba0c620011312a18a14e0180930821630b00a70980920841aa0072d029244453a44653c0e81e52dd00100d0031770060023bd0160120000aa1ba06f22b1bc2c80a53373000381b81f13dd03e1aa83d13514b06e11e07100810506006a09904006133e0793ca0172d22e80620190830780bd0a207b3662693a13d32432e60e81e52dd00100d0002d717700600f5a33bd0160120000aa1ba06f22b1bc2c80a53373001b81f13dd03e03b17c1aa96d15012d00802e5e93d603d33449329805905113b2381840181713b00b00a704f1b01aa11d03744a47a5a301d3bd00f0020060611ef09d06f04029a0250073221720360d33d40992d13523ab07d0052912932e324f0353ce0483d102d3d22432e60e81e50340261db00301036f2fe2d72dd00100d0001770120000aa1ba06f22b1bc2c80a53373000381b81ef13bae80192d23b93b236633e5872432e60e81e50d32fe2dd00100d0000610400000aa1ba06f22b1bc2c83009141825c541444922803b17c1aa8184930b005126934a0e312a0bd09c2082ec08309f05d0620e705e1053610080d115005420908b0731120310663ab2d13d43bd0020060c103609d0dd02931808d2f102c01f19e3223b101511f44653c3a13d304d,
0x14403000a52c93340391ee1f12291e841316bad14fc3d415f13b0000dd0a63341f122717a8555f52f51522f43663942d72562572291770412962dd1ad00100a05f0001f41ba3381f206f22a3000a52c93340391ee1f01779c133111b2d706f01f29a02502916e3d402016b0c735b4120000342cf14f0261db24213027e53c13c3d30e812429e2dd1ad00100a05f0120001f41ba3381f206f22a3000a52c93340391ee1f01e81778ec1fa02833444a3d647a03a02248e2d33713ad0392e82d20174b21ae1e944043f43e22451d16e11d08a05400300c01511f36f00001c29106c2e33410e81242dd1ad00100a0001f41ba3381f206f91436f4403000a52c93340391ee1e85c322941316b8fc3b92e836603904f2d305702247a1601ef01f29a0290050340261db27e53c13c3d301511f36f00006c2e33410e81242dd00100a05b0c50001ba06f9141bc36f4403008de0392294133dd44911dc4a47a03702211d2d30db0332d216b02034106c0c713b3d42d11ae3ab57056f56d56814805f2e32432e60000aa33822a0dd1840a533403e1ef0dbb9f0393c82e85260000dd0a55c733722974016bad13d43ab13b35b0c717515616b48f0032432e60e836f0001111322dd10c1242cf14f0261db1ad3444b00010b729e00a05f00d0120000aa1ba3382c933515680701534101e35800003c0dd1845480382291758552f51522f45fe3663942d72562572290412962dd1ad00100a0001f41ba3381f29143000a52c93351f01e916bad701f16b02916e1750c735b4120e81111322dd10c1242cf14f0261db1ad3444b00010b729e00a05f00d48f1560120000aa1ba3382c93350391e815688a05432d0202243d451d0000dd0a52c93350395c322973c1758fc3b92e836603904f2d305702247a44a1c119d11b06f29a02503444424213027e53c3a113c3d300c01511f36f06c2e33410c735b1561111322cf14f0261db48f0e812429e0b73310002dd10c1ad3444b000100a05f00d0120000aa1ba3382c93350391e818244916bb1860308d15b21623b0d40780fc15605b08a0c50540200c713b2803d42d13ab1480342432e60e81111321242cf14f0261db0b729e2962dd10c1ad3444b000100a05f00d0000aa1ba3382c93350391ef15685539b1522210a21430412962dd00100a0001ba06f9141bc3002c94483dd1825912f82fa1b815b8c00945150393c82e85260000dd0a52c93350395c7229740156b653660009141bc3001842c91822fd1b315288b2db04607333a2d10e52fa1383d40990620bd09f12a21b27a14e09e18a20348f01617202102302b03c08812e1670870440a30f01320864b034400005f4441302d02923a03594453cf44653c3a13d32432e60e80000aa33822a4700da1840a713297a20315b1b904e01f02502916e3d417217715615211117516b2cf14f0261db24213033029227e53c13c3d310c2e60e81241ad3444b00010b729e00a05f00d0000aa1ba33830110c8c713b17205f2912933ce2e33d13d224f00022a0dd2c85f917295730d2282d20330db3150943820d10544fc04e2d102528000a05f00601600006f22a36f0dd3012c80a60a53340391f133744917a9ae49849943d43c00e09c0ba2562572295501070eb44413044653c0e815211117516b1242cf14f0261db1ad3444b000129e00a05f00d0b70000aa1ba3383011e9177b103562285260fc0d407444319b33a0072fa32413814e3bd0990bd21b27a2033a348f01602102b12e1670870f00864b034400300001029e00a2d02923a03594453cf3a13d32432e60e84d005f0120000aa33806f22a4700da3012c80a71759ae49849943d43c00e09c0ba2562572295501070eb16b1521111322cf14f0261db44413044653c0e812429e1ad3444b000100a05f00d0b70000aa1ba3383012c916bb812412240071e93bc2fa3fc02001a01c01e0c713b3d451d57e57757657305316e18c1120dd0291cc17a02c01f16b0030003582913d210c2e60e81521561111321242cf14f0261db1ad3444b00010b729e00a05f00d0000aa1ba3383012c91e816b8e54fc06d0c90a135b0c71771752d128016b1432cf14f0261db3583ce3d13d224f24213033029227e53c13c3d30e81241ad00129e00a05f00c0120001f4,
0x122b2c90b79890d423702f1a44c30003392c906f4701f30394044832ff55b41615b83d13514b06e11e0710081891050d408902f0e34c326914a00600f0005a33bd0f100400c0120003392c906f4701f303903e40440c4104833dd1822ff3de17c1569363631f60891400e301126910a0ea04f1a505700000400c0120002c903940a4101843dd18241914fc4a47a16801d2d33c109b4c32050d702f00e43707830705515b39b3284332211434d200107a2910353ce02d3d204d24f07c3a03590233a13d31973a80cf03c44653c0000b30582d029204b0ad29620b3df41a0b20722cf24c18704115e05b0c513c08a0542721300f10042d218111212432c1e51f148b00b07d0242432e60f404444453a0ae0764453cf19100c0120450001f41ba33922b2c90dd0a703e1b41b813cbb936602f04f4c30572d30c809744a47a01d03b1ef01f29a0290050010353ce0483d102d3d20b20722cf24c1970764453cf20b1f148b00b3a80cf03c44653c0000040b30582d029204b0242432e60ad04444453a05b0c52720001ba33922b8de0740dd0a71f303e4831844133dd44913c9c133111b2d706f01f29a02502953d08000000400c0353ce0483d102d3d220b2721f148b19100b0001ba33922b2c90dd0a71f31844121308d61541bb0d216428a0d32fd2ab2605a211f29a06f02553d07308a0e506006209f10609e00100400c1f148b19100b07a2910353ce0483d102d3d204d24f04444453a0582d029203c44653c0233a13d30242432e60001ba33922b2c90dd0a71f1124b471ab00711f0030000041ec4f733538c00f00600c1ba18705404e02504501229f0001ba1be2c91bc06f43c44044444644a3d43d03d869a44930118411f85b16528b04e0250001ba1be1bc06f43c44044444644a69a44930118403b11fc6f0690cc0e108936310a17104f13c4b755613032527316612404b52b3e806f0430dc31808d02c01f4c511f2960db0070be0f10800bc0c83871120b705604705c06304902801706611100933444a2d22d10361251e547c3d52e72e424e0e84b000548b19100b00d00300000400c0120450000aa1ba22b2c90dc0b786946f0e12c51501291f810207b01126900000400c0120002c90db0710a541d18403b2ff3dd1823d418017c13c86946f0e136310a1710ea37f09235f08200000400c0120002c90db0710a541918403b2ff3dd4143d440a13093618d5040ad56611d00033922b2c90db0710a51f303b5842ff441124c4609c47806804809511500e0ce0b946d11d0cf0ad09308209809210c00148b0fb1bf01d2253de0db0091e50e819100500b00400c0001ba33922b2c90dc0a51f01f318403b1b811fc440ba47707f03500033922b0db0a55bb44111dba151738909607b2682693660000172d22e70e82d70001ba1be22b9141bc0dc0710a532c1f033418403b3001b817c10cc440ba47707f0351660da0ad35f10c0db0fb1bf01d2250e83de00033922b9140dc0710a51f01f303b3010dbba15173890690770172d22e70e800022b0dc0710a532c1f033430141110cd2b02a04b05300033922b0db0710a51f33014150db8a209a0b10740de1700b52ae40d47e0070401172653692e102c0c105a21c04302a52b06009105e05d32620f20e38f2c123700811b0810a00793d04fc48f0010023bd48b0030000041ec4f733538c00f00600c1ba1872d12e40091e500500b1be0191c90172d22e71bf01d22502844a3d527d02e35c04933447c11112500d19104501229f0000aa1ba22b2c90db1f10b78fc2e83b903936644304f05702217537c47a0c716015f2d71ef06f09d01f29a02502916e3d41720db36f2dd10c13c27e2423d353c1300e81240340261db29e1ad00100500a00000305f00d0b73444b00000aa1ba33800dbab35b2d10c23d417a13b0c71750db1560032432e60e836f0001111322dd10c1242cf14f0261db1ad3444b00010b729e00a05f00d0120000aa1ba3382c90dbd1d16e22411d26708a16b1e905417d0c717a2031770db01511f0e824213036f0001111322dd10c1242cf14f0261db1ad3444b00010b729e00a05f00d00c1560000aa1ba3382c90390dbad10313d408b0200000dd0a533722941217db8108a16b0540001f41ba3381f206f91436f,
0x19e10cb0de0080d71a000e2730ce46d1660b911d0e91930ad0180823bd0020060b00a709209d10c36902c05a04302a52b04b0400611840db0070be0bc0c81180803de11213a4b002e35c48b0091e500504933447c0030004d05320630662d12e40e20fa1be0191c90fb1bf01d22511c13903624e04705c0172d22e705602811112513004c54d00100b00d44a3d50e80b70120000aa1ba22b0dc03e10c91d3b809e37f36333e2ef46f0610690401af07700722b2ee13129836926502c0c105a2e12b504302a21c38b52b06005e05d00838f1503bd0060810a007907348f01627d02e35c48b0091e500504933447c00301032236f4d00b70005320630662d12e40e20fa1be0191c90fb1bf01d22511c13903624e04705c0172d22e705602811112513004c54d00100b00d44a3d50120450000aa1ba22b0db03e1f113a9242263e04d227f0300450001ba1be459075130c0441a0105a804500003e9144221248083171800c009415b0e50d913611a16f1f61621b00980920841560c10dd31808d02c13c05b08a0c50541302960f12d220b0d00cf1970b30ad0b24e138718127211212407d0ae0f402402303c07605804407211113a23e2791bd32c2ac21c2ca43b1e41e524304d3a14464453864442bb2d007a2cf1f12e624f3d353c3cf2e353a29329229124c0b748b3bd00400200619100c4b000b00d0120450000aa1ba]

def c_S3 : List Nat := [
0x11be0db1bc30107522913a9480ee1b40c70000aa22a0db8de0a703e1f24581f02280e4c7804244615103c0d91b80e52c50620233a15463a913307304601b02902c01f0e409e12f12500900711c3010c711d06700500b00d0030002d12e40e800c0f105f0350120000aa1ba0dc2c91bc0a703e1f23010740678140dd0210532430ed2e50003390db0a730122906f58f5fb13383818d4771364442b40440000db2c90a71f122903b5bb12fd4601a3a121502b28e03e0003390db0a730122906f4471258c04e221f0811330a537f03f0da0751530a814226815a0e41f70771281492833a920c0ed03d1a31df1de1862fe1f210e05b00848d10d12500133447c3f42f90025a33bd51a36f4f733538c00f00601002024e0391c90073010f100000305f04800911c00c00500b01229f0001ba33922a0db2c91bc0a703e3010741f12291b85ba4460e4c7804244615103c0d91b80e52c530e0890cc01a12500c09e0120001ba3390db2c91bc0a73010741f122903b06f1b85ba4463dd12589703b0a046d3632680620e40230773a114954600500100b44a3d50480120001ba3390db8de1bc0a73010741f122906f1b83d44463dd5f7125b8f06e0650900643851c922535c0e80450000dc8de0a71f122711d8210142430dd2e502c03205300e3a80d80d704203801c07546d09b4784773cd03f03b4464442d00a509703c0443aa1080561070eb11d04800911c0073010c70ee4b000500100b00d00300005f03544a3d533447c0670000aa1ba0db8de1bc0a703e1841f23010741f0067bd803b02f0973960ec11211d3c614302c0dd0140210532430ed2e53a95463a10230b700100b24e44a3d50c70120001f41ba33922a0db8de1bc0a71f23011ee1f022606f1e811d8a80753b903f02f0a50a418305c00100b2d22e733447c0001ba3390db1bc0a706f4491eb11d83e06902b0773a11495463a910c01200033922a0db8de0a730122907111c81402a0210532430ed2e50003390db0a73012290715fb10c9120f414604403c4444464774780a10c92c50f506d5463a10230b700810e1095232b54b00063f43bd0020120000aa0db8de0a71f21ee1f02270ee9121b21470001f41f21ee1f01e85c00b78880684461544780d204209314137f0920820da1530480d614226801f0e402900906903e07700702b1490323013a10c75462b53a92e501b2430463ab06300500100b00d00300005f0352d12e40120000aa1ba0db8de1bc0a703e1843010741ef067c770384443980a346a07f0003390db0a730122906f44104886336d53d11112f4e80342853a71f11db10155b45d2260040670b71e72433a102d4460484440350852e63d33d253c3d153a3ce3580ee4b000100b00d0000aa1ba22b0359b904e01f02502953d0730e50e606209f09e01613837c1123480153870fd10c07d0ae0bb02402303c07604407c11132c2ac1e532048b2a836f4be3394044d00100004b000100b5870b707a2913a03590353ce44453a4453cf0483d144653c02d3d23a13d304d24f2432e60f90853580ee00d0450000aa1ba22b9140b782f3b94c336644304f0570c809744a47a01d03b1ef06f09d01f29a02502953d0802db2d220b04b0d00cf1970ad2060b318127211210c51a3223b10052cf24c0353ce0483d100336f4d000048b32c4b00582d029204444453a03c44653c0233a13d30bb07c3a03590ae0764453cf07d0241112ac1e532007a29102d3d204d24f2a83390100b700100b08535800d2432e60ee0000aa1ba22b91403e10cb343d629c0aa02e03f0c412d2510ca0113c42ef0d105419b1b904e29a06f01f02502953d0732c50e53bd00206209f09e3a30160353ce0483d148b04444453a03c44653c0231112ac1e532007a29102d3d204d24f2a833901000100b08535800d3a13d30ee3b132236f4d00b70000120000aa1ba22b91403e1f110c8b10a20de09a0b50741a617b2612fe0d302c05304302a52b06005e05d00838f1500060810a00790730160e611202719f3870fd10c4d000053205604705c06304902801706611100912548b1300fb0e20fa11c0ee1bf1be13904c33444a01d2d20192d10361e554d47c3d52252e71c92e424e0e84b000500100b00d5870b70120450000aa1ba22b0dc0ee,
0x11092b500c0120001f41860db2c90a71844041f32273dd1ee0393da13a8552142750003023002f62fc2fe6ce0e68140211222432b12e51cb2b513e0c713a06700100b00d0350e800c0120000aa1ba0dc2c91bc0a703e301067a8804831600914900711c2f23010c70674b000500b00d0e851a36f0f10000034f733538c00f00600c01005f03503401229f0000aa1ba0dc2c91bc0a703e3010740678a209a22d02f07434e0a41822152643463f712806d5463a102b03e06702c04300920b00704004b0140240212430912e50650641092b500500100b1c935c2d22e700c0120001f41ba33903c1860db2c91bc0a703e1844041f3301074227067abe55a5553933250c90a155347847732344644408f0880a33cd06807f2d00950b90870d61420520771d23200690010641c906535c00810e3f43bd0020060140212432e500900500b06b13d0911092b500c0120001ba3391860db2c91bc0a718440430107422741403906e446067aaf26a2ed29d0e65192cf0862cd07005030203403013c2960670e81db4d200100b00d12432251a36f0f10000034f733538c00f00600c01005f03501229f0000aa1ba0dc2c91bc0a703e1f203495a1471f72c51280620233a154601a16107306304601b25502931808d01f15b00913c09e12f00703a0223010c711d1484b000500b00d00300022535c2d12e40e800c2960670f105f0350120000aa1ba0dc2c91bc0a703e1f207413cbab2431612e501a3a95463a102b03e15b2d74b000d05f2d12e400c0c70350120000aa1ba0db2c91bc0a71843000741f122603b1b815b86f34502501b04607314736615a1f72c51280620233a154601a16115b4b00002d12e400c02222503a35c09e12f0c700913c00500b00d2d705f0350120000aa1ba0db2c91bc0a71843000741f122603b1b844615b81b0dc04606f07314715a1f72c51280620233a11495463a92e52430210143e804331808d02c01f13c00b00d0002d12e400c29605f02222503a35c09e12f0c70350120000aa1ba0db2c91bc0a71843000741f122603b07113c81114114009308248e04203801c4784773cd4464442d003c0443aa1070eb16806304601b25502931808d01f16500914800703a3010c70e44b000500b00d00300035c2d12e444a3d50e800c2960670f105f0350000aa1ba0dc2c91bc0a703e1f20741f0148d463a13a902b2e503e24315b3ab1681652d74b000d05f2d12e40c70e400c0350120000aa1ba0db2c91bc0a71841f23000741f003b06f1b8165ba154602301a0b71610c70001f422a0db2c90a71841f21f022603b1821e81ee16880e0d80d70b107509b03f03b0a509710805600100b44a3d533447c0001ba3390db1bc0a706f1b81e9165c4636d4784440423881860930821a32430980920ed2e52693a907b14900c0c72fe00005f0120001f422a0db2c90a718422603b1821ee41016186f14715a0081f71051284e726834515309104014910b0323a90252e501b2430463ab06300104100b00d0002d12e400600c29602222503a35c2d705f0350120000aa1ba0db2c91bc0a718430007422903b06f1b84461ef15b8551612f52f43660003029142c91bc1843002f603b1822fc1b3153ba804203801c4784773cd4464442d003c0443aa1070eb0b706304601b0dc06f14715a0081f71051280e106903e02302b3a10911495460403a933f2e52430210143e804331808d02c01f13c4b000b00d0002d12e444a3d500629605f02222503a0c70e400c03535c0e80120000aa1ba0dc2c91bc0a71841f23000741f003b07114890a1710cb0ea0e90110181024532ec1f806e1290711500023bd00c0120001862c918441941d03b1823da00317c3dd147c4636d4784440423880930820980921863ab2691a324307b0ed2e501a3a95463a102b03e0ee2fe2d74b000104100b00d00005f2d12e400c0c70350120000aa1ba0db2c91bc0a718430022603b0711b813c8551611522142752680690962962d70001ba1be3029142c91bc18430003b0711b84460eea433ab2e50ee2b52d12e40120000aa0db8de0a71f21f02270e491d0e40c713a0300670350e800c4d200100b00d0000aa1ba0dc2c91bc0a703e1f2301067d8d1ac19239c21623b2762c602203929d1c92250001ba,
0x180713125b02c11704302a01406a2a400906048f3d811203f03b02f0e20fa01b4e34b204705c0590370330310171110e44b000500100b00d0032d22e744a3d533447c4d003405f5231093ab2432e52b504a0c70352d12e40e80120000aa1ba0dc1bc07403e2281f20f18e411d0e804a0000aa0dc2271f20a70e4aa13a10cc02308906236309e12f0a007311205605c0630970a439604603b02f01b1a818e0fe2b330837b0070e60220390203010c70673550500f113017948b03400c4b000100b00d00300005f03524e1c92252d12e42d22e744a3d50e80120000aa1ba0dc2c9034ab212204b0140240212430e42e511d2b50e848b00b0120000aa3390dc8de1bd0a72270678a20b109a02c0de0740430b51700141a62ae06a24337447e0602e50900641095102b52df1120c70f630602744c0fd0670093d813003b02f01b05604705c0630500370330310280170660a63551110344b000500100b5390b600d00005f0351c922554d2d12e42d22e744a3d50e800c0120000aa1ba0dc2c91bc034afe1a32d718602c11704302a01406a04b0ed16113c3de11215b0670073010c713a0f14b000300005f03506306605c04701705602803f05933447c0091300503553d802f0332d22e701b0312d12e403b03711103444a3d50e800100500b00d0000aa1ba0dc2c91bc03e06794715a0081f71051280e106f0dc31808d01f0690ee51706b0913a112b0401495460323a900104100000600c0172d22e70fb03744a3d502222503a35c29605f0120001ba94a22a0db2c91bc0a544907407118422903b3001f03345fa161a432f626504009105e05d00838f3d00810a007948f0060023bd00c0170280490332d22e703744a3d505933447c0120450000aa94a0db2c90a507407103b1f115b81406a02a04b0530ed3a914813c3de1120674b000c06306605c0470170560280093d802f0332d22e701b0312d12e403b03744a3d500100500b00d0073010f100000305f0350120000aa1ba0db2c91bc0a507403e2293010678695170773a11495460172d22e70fb03744a3d50000db0a50712293011f03345f71488321992e528f2430000db0a52291f348113ca432f606704009105e05d00838f11b3d00810a00790730060023bd00c06602804905933447c05c0470170093d802f0332d22e701b0312d12e403b03744a3d500100500b00d0f105f0350120450000aa1ba0db2c91bc0a507403e03b3011f10678070400be04b0bc0c808011206006a01402a11706724309111b2e51095102b52df4b000300000c04906306605c04701705602803f05933447c0091300503553d802f0332d22e701b0312d12e403b03711103444a3d50e800100500b00d0f105f0350120000aa1ba0dc2c91bc03e22713ab690c105a0001ba94a44d44f4530740713df3006d211781406a02a04b0530400070be0bc0c80801120674b000d00300005f0350630560000aa1ba1bc0a55c35c95cd70b70d7111ea1ec07407103e1843df69b69d48030106782c04311701400706a04006026548f00100b00300005f03502f03b03f00d0000aa1ba1bc0a570b70d71107407103e3df69b69d4803011f10678a202c0b109a0430de02f00903b0a44bf0971180742772181e31e22170141fd0c80b51701370211a62ae2dd2430e437447e2e511d0900645102b52df0c70270fd03400500100b00d00005f0351c922554d2d22e744a3d50e800c0450120000aa1ba0dc2c91bc0a70348141220212b12431cb2e513e2b50670c70e603400100b00d0350e800c0120000aa1ba0dc2c91bc0a703e03482404b2430ed2e53a91492f201200022a0db8de0a71f32290e68c10dd31808d02c00e0d70b109b2540090e603b0970c805704f26903e0e302b2ea3a154608906d13a06b13d00704004b0140243ab0212430912e51095102b52df0c74b00050010412d12e444a3d50e82960672490f91b300b00d12703451a36f0f10000034f733538c00f00600c01005f03501229f0000aa1ba0dc2c91bc0a703e0742280678e60c105a06902a0003023002f63df44a4460710e6aaa0b30cf1b005836d03c1a42d04464441823cd47847738d26408f0c90a13463f71572c512806535c2370641c900810e3f43bd00200606b13d04b0242432e5091,
0x12b500815006535c5102df00604a0c70270fd00005f54d0e80120000aa22a0dc18403f17c0a70f180e1150ce09546d0b906807f09c0ba4464444784770420cf0ad0380930820980920fb3de38a30f02c11705304302a01406a1410093d803f03b02f01b05c0590370330310490280171110483ab2430ed2e51af0073010f13223b14b000500100b00d0032d12e42d22e744a3d533447c0e836f4d003400005f0350000aa1ba0dc1bc07403e048ba154651701a1d207b3662690000172d22e70fb03744a3d50001ba1be9140db1841bc18222903b0a507144a3001f033417c0fb85e00805d1d938f0060810a007906001611204b05c0470560120450001f422a0744151ee5c75c95cd0715c414194113a10c0480e404b0244b000d3b10ed3ab2432e51af0073010030f132236f4d003400005f0352d12e40e80000aa1ba0dc1bc07403e0a70488161410003399140db2c81bc07403e2290a71ba3001f1141a9401b03f0460a50730813720aa33b0081ee09f06809e10603c0880440584464442d04784773cd20011304203801c0180c409308248e0b00a709809215b3bd0020062d12e433447c03a35c0600240091410140212432e51af00730100332236f0003b14d000500b0120001ba3399140db2c81bc07403e2290a73001f18de14188d5901890a21b70d407802f0a407915b00810506203e02302b3a154601a07b36626900500100b0002d22e70060120001ba3399140db1841bc07418222903b0a73001f13de06f8de17c15b81b34504616d07312d07103f06e0a503d08113514b4e211e00b2d12e433447c00200f5a33bd0120001ba3390db0740a73001f106f8de1b24460033e115b80e1150ce0bf0950b912106807f0520880a30874464442d04784773cd04203801c09308248e09809214102c04300100b03a35c0073010000030001ba3399140db1841bc03e1822290a744a300071141ba102b54603e01a1d207b36626900100b0000001ba3399140db1841bc18222903b0a744a30007117c1418f411204414644403c3884460824780920422691aa07b01a5463a10230b73b102024e04b0242432e50ed1af00730100332236f4d000005f0001f422a0db2c803e2291ee0a72261e81f013a81114114009308248e04203801c4784773cd4464442d003c0443aa1070eb44a3d503a35c0073010000030000aa9140db18403e1822290a71e910cb6e01c03f48e07505216c1951b91273c614302c13312504800910c00500100b3b102024e03a35c01402100d0e404b0242432e50ed1af0073010030e832236f4d003400005f0350f10000aa1ba0dc1bc07403e0a7301048c7844604208839a06846c0003390db2290a730106f44512791705302a01406a04b0400611840090073d80be03f03b02f01b0bc0c81180800590370330310490280170661111270f12432e51092b504a0c700500100b00d0030002d12e42d22e744a3d533447c0e84d003405f0350120000aa1ba0dc1bc07403e2280f1c774440a10443630ad2a137f3a12ef0230610d004022b00716100915b36613a2ee29804b0142490240214b00053b13221093bd38f0641c90902252432e52b50f91b32e200b00d00815006535c0e85102df00604a0c71270f151a00333901036f4d003400005f0350120450000aa1ba0dc1bc07403e2280a71278a21b507802f4c325444300100b00d2d22e70e84d003405f0350000aa1ba0dc1bc0744043df1f30a747044a17c3001b206f039161bf726406d0a454602f3a12b029b02b59003e0c105a1d202a00100b2d22e71090641c906535c0140212432e52b504a0120001f41ba3390db1bc0744042270a73001b207115b86104033e00720b27400913a00500b2d22e751a0033392ee29804b0242432e52b538f0641c906535c09022532236f0003bd04a4d00100120450001f41ba3399140db2c81bc07403e2270051f30a747030113a89a07402f1820a42643f706d5463a102b03e1d20a213a02c04300100b2d22e70641c906535c0140212432e52b504a0120001f41ba3390db1bc4042270051f30a730107113a81825a22a1131f01a01ee0c90a108f4784773cd4464442d00880a308706807f0520950b91210d61420bf0023bd04a0120003390db2270050a70711b313a,
0x11690462d20801810f00fa0e20c42d13d42db17206732200736f2fa3a83fc03201a04206c0380f701c01e0c70aa3202de01403e06807f05207002402102302b03c0880760440a307c0580870720864b000500100b00d00300005f3582912933ce2e33d13d224f2cf24c2d02923a035944453a4453cf44653c3a13d32432e60480340350000aa1ba1bc0a70678e506209f09e0160005ba5be5c03dd1f10fa8e506209f09e1010f054220b2700001f433922a4724744784800da0a75ba5be5c006f0393dd3010e2a9a04e06f02501b0460c300b07d0001f41ba3399140a75b45b65b85ba5bc5be5c05c444044444607406f18441247f3dc0c486725420b0f00c44b004832003e02b3a13d30140212432e62de0700862cf24c00100b0520872d029200d0073a80423d103224f0383ce0032fa01a3d23fc01e35800005f01c0c70aa0352910340000aa1ba1bc0a72c906782015e3d41c72d10670001ba3399140dd1bc0a70742292c91f41f31b406782f1b64c30e236614a0672cf24c05807c3a035904444453a0764453cf03c44653c02302406c2e32d21810d329620b0073a80423d103224f0383ce0032fa01a3d23fc01e35800001c29132003e02b3a13d30140212432e60520872d029200b0001f41ba3399140dd1bc0a70742292c91f31b447f06783f1b11c10a544a11b33447a0673d60220d913611a0bc03a05716f1f616248e04f0980920844d20010722cf24c05807c3a03590440764453cf03c02302407f0a344453a06808844653c0f729306c2e33df41a4040100413310d329620b0073a80423d103224f0383ce0032fa01a3d201c29132003e02b3a13d30140212432e60520872d029200b0003fc01e3580120450001f41ba3399140dd1bc0a70742292c91f347f17d0679560c331808d0460a201b0783b902f4c336614a00107207d2d21810d32963fc20b00b0001f41ba3399144701bc0a75b65b85ba5bc5be5c05c407406f40440c41003e0392c91f347f3de17c0e2b1808d2552d70001ba94a9141bc07406f2c93002f61830d3bd40202d105406708a0e506209f09e1060722cf24c05807c3a03590440764453cf03c0230240520872d029207f0a344453a06808844653c03e02b3a13d30140212432e60073a80423d103224f0383ce0032fa01a3d23fc01e35800001c29100c0001f41ba3399140dd1bc0a70742292c91f10c4b343d629c0650aa03f0c412d2510ca0113c42ef19b0d13220540b81b933104e16a29a06f01f02502901b0460670c336f0d32d12ba2c515f3d43bd00206d0c90a108f13b0b404a4b000005f2913ce3d13d224f07205807c3a03590440764453cf03c02307f0a344453a06808844653c07d02432003e02b3a13d30140212432e62de0700862cf24c35800100b0350520872d029203400d0120000aa1ba1bc0a72270aa8d61541bb0d216428a0d32fd2ab2602dd5a20001ba1be9141bc44444644a06f3de3d83da1850d386f29a02511f01b0460c300107d32000b08a0001f41ba3399141bc0a75b45b65b85ba5bc5be5c05c443c44044444644a0743d03d43d83dc47f2c918406780c1723a924e3d224f01200022a0dd0db04885e00805d15038f0600810a00790730240a50970a404624303f03b02f01b2e51901741a818e0fe1af10140e2b330837b00744d03a0220390203015843420c70673cc2cf08632f3550700503222a813017948b36004836f3394d003433444a2d22d147c35c3d52252e71c92e424e0e800100b00d00300001005f0350120450000aa1ba0dc03486704a0000aa3390dc1bd0a72270679af2e500724333a01530135d37c0e235505013004800100b00d0030e836f4d003400005f0350000aa1ba0dc1bc0488140211222432b12e51cb2b504a13e0c700100b0120001ba33922a0db1bc0750a72280e28b10a20de09a0b50741a602c17b2610432fe0140d306a2a400906048f3d811203b02f0e20fa01b4e34b204705c0f63060370330310170a63551110f13ab2434a02e50641095232b504a0c702744c0fd0484b000500100b5390b600d0001c954d2d12e42d22e744a3d50e84d003405f0350120000aa1ba0dc1bc074048cae08f2a13cd3a12d00230580d00b31641f42024b52fe2ad0d304b0e40240023bd2432e5,
0x13d101501e35803b03744a47a02214f01a3d20383ce17536f00000305f00033922a0dd0740a52c91842290713dd1822fc3002f61b25903de0988083171800060023bd0120008de3de3d03db3e10ff83d13514b11e18905521623b06e09a07102f0080331052d20892e80e303926914a04100b00600f5a33bd00c06c2e301a3d217500301501e35836f0000120003399140dd0a52c91842290713dd1822fc3002f65903de17c0ee8080e715016d0ff03f0593340c13d60d905503a16f2f548e0982f43660a804100b00600c01c2910423d117500301501e35836f00005a0120003399140dd1bc0a52c91842290713dd1826d23002f61b30a8b340593d603f03a10448e14a0eb0a20b10de0b500100b00301c29106c2e303b03744a47a0220001ba3399140dd1bc0a522903903e0711824181b83010de83302f2d209a2e80740390003390dd0a52290713015904160eb80e1150ce0bf0950b912106807f05209c0ba0c61070eb08e0b708303e0e210e0080fb10d10a2960ee01b0313ab4b00012d029244453a44653c3a13d32432e60063f42f93bd00200c37301501e35836f00000305f09311106700924004803403500500b00d0120000aa1ba1bc2c918406e1f047f0e28553291521c42142752680e20690960410090052962b100100b2d70001f41ba33991447247647a0741bc0a52c91841f206e1f01ee3001b83de4460e28080e715019c03a2130223d617347a33406844a04909c3aa1081070b708303e0690e110109131808d13d0842d706b2010cd4b000b2d029244653c3a13d324004800d00600c03224f17537301501e35836f00000309303411106729605f0350120000aa1ba1bc2c91840711f01ee3003dd10a83d13514b11e06e0c00710940081d510500600f5a33bd00c0120009140741bc2c903903e3003dd1832ff3de3da10180e1150ce0950b906807f09c0ba1070eb0b722d08334e03e0e21c42b101f3c305408a0ee2151bc4b00012d029244453a44653c3a13d301a3d203224f17537301501e35836f00000305f09311106700924004803500500b00d3ab2432e60340000aa1ba1bc2c918406e1f047f3010eec8006807f05209c0ba0c61070eb08e0b708303e0e21c42b101f0dc39b04e0c505b0cd4b00012d029244453a44653c3a13d317537301501e35836f00000305f00924004803500500b3ab2432e601b03111106700d05a1bc03224f23927101c2912123970f729323a39906c0932e30340000aa1ba1bc2c918406e1f047f3013dd0ee9121460f408e09c0ba0c606807f0520950b93200d614226809600100900500b0001f41ba33947247647a0741bc0a51f206e1f01ee1b844a4460e2c054ec03a03954a3d62e85303342d257d04947b4de1831120ec0283aa44a47a02214f2fe4b02cf24c2d02923a035901c2910383ce06c2e301a3d203224f34117537301501e35836f00000305f0350340000aa1ba0a52c91842291f01ee3dd1820cd9710c80ea02801144a1020cd47a1f809010a0bc0cb0490e93340183d61941581290651f33f70642e82d203302f3b90c400909305b48d00751a0540fd0800f635b01b0730310663ab08a2d12c515f3d406d0a108f0c213b0b40c74b000500100b0032913ce3d224f2cf24c44453a44653c3a13d32432e62400480340a61110670b600d0023bd4f733538c00f00600c01036f00005f03501229f0000aa1ba1bc2c91842280939c63d647a33444a05903703f03b07509b0a80b100d2913ce24f31b13b0c70350340120450000aa1ba0a518422806f1b30c491509500e0680ce09c0b90cf07f0930ba0980ad26935f07b1520d005508332943450803e1c40ee2b10fb0e22960c400104100b1a32fe0001860001ba33991447647a47c0741bc0a52c91843de3dc4491f303b18207109386f0dc31808d01f00094a0743dc4490713002f61b90fb91509500e0680ce09c0b90cf07f0930ba0980ad26935f07b0d008303e0ee15302c05a04302a00104100b0002960c40001ba33991447647a47c1bc0a52c91841f303b18241407144a0e283e0690830770d035f0aa00033991447647c0a51f303b4140713010c487f1660ba0da0ad0003394760a51f307130140b0aac4a09747a03b0c80221ef09d01f05729a02904f01b,
0x13d32400480a60b63ab2432e606601b0312d13d417202c06f03503411106700d0120000aa1ba1bc07122709483e0830960d02680b100100b0001ba33991447647a47c1bc0a51842c80711f341303e0381b21b80b18b30c61630520841213660bf0003399144721bc0a51840711f318230003b1b30c08ce0b900e07f1150d60ba0950ad06808209c0920cf2691aa07b00100b0003b10070030001ba33991447647a1bc0a51842c80711f341303e0381b84100b1bd60653342992280492512d20bc5ec0110173c40512ef1180d144329805419b1a208f2913bd2ba0c93d104a06d3d20a13ce0800662d13d417232251a00333901036f2fe3b100005f01200022a0dd0a51842c82271f303e039098a6909207b0820070940930aa0030003b100033991447647c0a51842c80718de2911f341303e3010948510d148a05419b34c0103bd32236f0003b10120009141842c88de29141303e40a41003909483e0690830770d000033947c0a50711f3301411093b5b17a3ab1e82d115f3d40c213b0f60c71390fd01e1855a23fc4b000005f3582cf24c11053a2432e60480340350a61110b600d0120000aa1ba0a618506f8552f52f436609406f10b01f02502901b0310d32d12963d40a802005408a02c09801517501e09336f04100b00300005f35824004803400d0351110670000aa1ba1bc2c918402ccce4cf5900ee00b0001ba3399140dd0741bc0a522903903e06f3001821b82fc2fe1b20948c10c00943090dd37931808d02c4080ee0cd0d70b112c09b03b03744a47a02214f0d32960e200b24004800d11106701c2910383ce01a3d217500301501e09335803436f00005f0350980000aa1ba1bc2c91843dd02c83d31c2bd2bc3382820083631571050e300600f5a33bd00c0120001862c91844064100393dd1823e33e13de0c08332d202f2280d40941890c000033922a0dd0a52c903906f2ff3e0094c8e03a14a3d60393342e80592d203f03307502f0d807800e0a200100b00301c29106c2e30001ba3399140dd1bc0a522903903e06f1821b21b61b80ee8603290cd31808d35206a2b10143c03bf0012432e60d32960e217536f00000309311106709824004803405f03500b00d0000aa1ba1bc2c91843dd44b0cd83703b44a12c47a0b502214f05b0c50a80383ce01a3d20003390dd0a52c918422903906f3dd3010e283101b2d10253d404e0200003390dd0a522906f3014120a886b2be13d37e09151c0ff0e20ee0a848f09800900500b3a13d324004800d11106700c01c2910383ce0423d101a3d203224f17500301501e09335803436f00005f0350120000aa1ba1bc2c918406e09883d1352bd2bc11e2820081571050e30ff00000600f5a33bd00c2960120001ba33991447c0741bc0a52c918440641003903e0711f13e13dd3003de0ff83e0690830e106210131808d2d700b0001ba33991447c0741bc0a52c903903e0711f13dd3002f63de1830ffbd40202d10544fc08a0000dd0a62c92290391f13343dc0ee83d31c2bd2bc3382820083631571050e306006a0a001402804344a02c47a0de02214f0e22432e600600f5a33bd00c01c2910383ce01a3d217500301501e35836f0000120001ba3399140dd1bc0a52c91842290711f13e13013dd0e288416226911a0e30ff08900c0001862c91844064100393e11823de3db0e383d1352bd2bc11e28200815710506208303e1d20e21c42b101f0dc01b0312d13d409104e02013d0c506b05b00100b2d029244453a44653c3a13d300600f5a33bd00c1bc03224f0120001ba3390dd1bc0a52c92290390711f13e13013dd1830e28e50ff09f09e10609c0ba0c606807f0520950b91210d61420bf00033947247647a0a58de0711f13e13dd3de1b30e2a282d20940170c007900022a0dd0a52c90391f13e00a89e02862082be1ce00810e51c0980a20a82960de02c05a04302a0143520cd14f05b08a0c50540203d42d10e20011110670063f43bd00200c01c2910383ce06c2e30423d101a3d203224f17500301501e09335836f00005f00924004803403500500b00d0120000aa1ba1bc2c918406e1f00989893a509a02f0332d22280940c00ff03f0593340e53d60d913611a03a16f1f616248e0980920840ee00b00c01c291042,
0x11032e51092b50c711c01300b00d0190120000aa0a70db30107101f9f43705a200e0f21d00530770f809612102a0691a70093ba4d403004c02e01d01902d3843763770ac00500a00401300b00d1c922535c54d0450000aa0a70db22b0198073bb3bc2fa0030000040130120001bb44d44f4533010714064104143d03da18400ea9e0852ce4894d43ec11100e24c35800d1ae48f57e57757657349c3444b000a00401300b0000aa33800daf70094d402913f0364b11323d42e42d104600e33a2042fa0730e03fc0990620bd0fa12a21b18a27a14e13802102302b03c08812e0440a31670870860000051ae57357757648f57e49c4b034400a00401300b2cf24c2d02923a035944453a4453cf44653c3a13d32432e600d0000aa3380a700eadb24108b0073a80032fa00000091433832c32e33033233740640840a40c40e3dc4104141842c070700ea9e04c2ce03048935e4d41553ec11100d54d0e80ac2ff33538c00f0061ae57357757648f57e49c4b034400a00401300b01229f0450000aa3380dc00d8400910321d32e524302406005e00805d15038f14419617f0e007509b0780290070093012f75a24d40fd0300271ed1600fc16e2810c729e00d0e40ac0060030000051ae57357757648f57e49c4b034400a00401300b2e42e73d547c54d54e0e80120450000aa3380dc0a700d88714e2d02713cd3b607a3ba04d2e524302406005e00805d15038f14419617f0e007509b0780290092f74d403004c02e01d0190360ac0060051ae57357757648f57e49c4b034400a00401300b24e1c922535c54d0120450000aa3380db0a722b00dc8b00e24004803403500b00d0000aa1ba00b9c000838f1500a008102804944a33447a3d611402203a01805748e19b0b00a704f01f3bd0020063220730160a80150b131917501c01e00e00905a01b0310662d13d417202c36f06f11106700500b00300005f35829124004803400d0350120450000aa1ba1bc00e8332d202f2e83b903936644300100b1750033b101501e35836f0000001ba3399140dd1bc0a51842c844906f22930017c01f89b03b0d703700e44a0d847a07509003f0cb0590e93340183d61941580651f33f70642e82d203302f2c53bd0023b906d0a108f04a0c40c70012913ce3d201f02900905a24004800500b01b0312d13d417202c06f03503411106700d0120000aa1ba1bc22800e87305a0b10c70940662d13d417202c06f0350341110670000aa1ba1bc07105a86817309c21309f15708331808d2f105a00b44653c3a13d309831901b0312d13d41720060160790172d22e803944309a24004800d17536f00000305f01e35802c06f0341110670b10c70940350000aa1ba1bc0713dd05a83e0690830e106200033947c0a50711f12ff3db0839c000838f1d90a008102804944a33447a3d611402203a01805748e19b0b00a704f01c29117500332201501e35836f00005f0060023bd01601204500022a0dd0740a51842c80712291f117d09a84908133437e3d610503a0600af06a10201401102a25205a00e05511521350609517306809c21623b09f09a15702f0790330172d22e80394430412432e60060160a206208303e0962680ba09831901b0312d13d41723b132201501e35817536f00000302c06f44653c44453a2d029205f00100b00d1110673a13d30340b10c70940350000aa1ba1bc0713dd1b817c05a8084241ee09f09e10611309c0ba0c601806807f05219b0b00a70950b91213660d61420bf00600200f5a33bd01601200033991447247647a1bc0a51842c80710392c01823001f11b30ba8111020ea0af05703a0223d647a33444a0493aa10811204701747b2d21b02e81a40393124b02cf24c2d02923a03593ab2d13d42432e603224f3683191721113b126c05134a0423d101a3d234c0383ce17500302c32201501e35803436f06f06700001005f0350000aa1ba1bc2291f00b1b340593d603f03a1310af1f91020eb0114430ea04f56c0572760de01f0dc04e00100b1750033b101501e35836f0000001ba3399140dd1bc0a51842c84490712294123010988fb2f10b10c00070980943b10fd0800f635b0732ba15f06d0c90a10c204a4b000b00300005f3ce3d13d22cf24c2d029244453a44653c3a1,
0x13d301402100d07d0242432e60180000aa0a722b01f85400708a3bc2db0530770d23270da2c40f837502a06917334d16634b1a733a01500923302953d0730e00fa09e11201f36f4b000300000504403c0234d425f00a00401300b0700862cf24c05208708e0582d029223d1670bb07c3a035907f0a344453a18b12e0ae0764453cf06808844653c03e02b3a13d301402100d07d0242432e60180000aa0a722b18401f8e50f21d12620960950b908a0092db32205420b04b0d00cf1970ad2060b34683872720050582d029207c3a03590440764453cf03c0230242432e64d425f2cf24c00a07f0a344453a06808844653c03e02b3a13d301800d36f00000401300b0450000aa0a722b1841f301f8190480180000aa0a70db019bfc03401e01f3cc2cf25f0180e800b00d0000aa0a70dc01897e1220600140240212432e51d303503401300b00d0190e80180000aa0a70dc184034ae52433a90215460143a112202b17e03e10e13f2c520409e03512f3f43bd00200d0190180073010033c902024e02201f2250e800000401300b0340120000aa0a70dc1842c9035bab13a24310c2e517b1d30344b02d12e40391c90e40e60193c902024e02201f2250e800000401300b0000aa0a70dc1841f0034c5a03442810d03d31e26b28400810e17e1220140212432e53a95463a102b03e13f20403500600f3f42f90025a33bd00d0190180073010033c902024e02201f2250e800000401300b0120000aa0a70dc1841f02c9034aa13620cc34f0890f200a00401300b00d0000aa0db22a07503b2c93db035b630892e90cc47747d01a4443a054604407c3a10f40bb0231120b70ec05609703b1a81d74b044a3d50e60190073010033c902024e02201f22500000401306304601b0fe11600b01800d2d12e40e80120000aa0a70dc1841f02c93dd3e30348a402f1b418e0fd1d60f60640e40c70000040131c92d22e70190e81c80500300180ac00b0b600d0450000aa0a70dc22801fc0d1fd0900e40c70270fd5a248448348248101800901f4d400000500a00401300b00d22554d44a3d50190e80000aa0a70dc0740188184531590e906e0cb07100810504f10313317b1d303504c0073c91271253010220390200c73c511d0340060023bd00300000d24e1c92252d12e444a3d501900901f4d40e800500a00401300b0120000aa0a70dc07418401880833b1f02001ff0181d10b00a71542690d207b1aa3dd0060023bd0004d400a0070030040130120001bb07406f18441303844644403e2c81823db04fb6309e03512f0130120001bb0a70db0741f13dd22944603b3e32c903583b09709b0a019600b00d0000aa0a748506f1f13e204c8cc3dd08900a0040130001bb07444603b2c93db035bab13a24310c2e517b1d30353c90220390200c70344b000000401300b24e1c92252d12e40190e80000aa0a70dc0741841f003486316804610c01b05b02948d0e00354b000d2d12e400901f4d400500a0e651a4f733538c00f00601036f0073c902024e0222250033010c701900000401300b01229f0000aa0a70db0741841f02262c903589703b0ec09b1121961830cb0a50e903f0180754532ec14406e1500710081050890cc01a5463a10230b704c3ab1032431332e50354b00060023bd2d12e444a3d533447c0e601912500901f4d400500a00d0073c902024e02222500330100000401300b0120000aa0a70db0741841f02292c93dd0358e70080d915015114404207547803f4460a503c10810700601300b00d33447c0120000aa0a70db06f22903b2c93dd3de1e904c95a1471f700812810509106b3dd04012b1490323a900600a03a35c0073c902024e0222250033010000040130120001bb0db22a0741842294462c93dd5fa035c910f103402c04b02400824338f20b10e2e50650900640e41095102b52df0063f40025a33bd00d1c922535c2d22e701900901f4d40e800500a00401300b0120450000aa0a70dc0741841f0227034b3e27406124904015c2ee00751a3224b00034f70100f902617c33538c00f00636f00000420b00d2983bd01300b01229f0000aa0a748330106f1841f01f32910054142c803e03480704047e0910030000009141843dd3df3e13e30384142c902c814021043243,
0x1014ab533f2e524306a0140dd0534d400922303005035500d0ac00500a00410306005e05d38f0790172d22e70a002844a3d508104933447c0083d01110180020e83bd00601300b0120450000aa0dc1f141501481402a06a05304b0ed3a913c1480090c70290a90e001f3de1124b00054d40300503550ac00a00401300b24e06306601b0312d12e400d05c0470172d22e705602844a3d50e81110180190120450000aa0dc1841f001f85e00805d15038f10314419617f0dd07509b07800902a01406a05304b0402430612e51841d301f0060054d40300503550ac00a02f03303b03703f0590191180070be0bc04933447c0c80800030fd0f61120474b00630662d12e405602844a3d505c0172d22e70e80a61110180b600d00000401300b0120450000aa0dc1841f03dd01fab536b2e524306a0140dd05304b02c10305e00805d15038f14419617f07509b07800901f00502f03303b03703f0592c61184d40300503550ac0be0bc04933447c0c80801dc51a0fd0f61120474b00630662d12e405602844a3d505c0172d22e70e80a61110180b600d0034f701036f00033538c00f00604100a00401300b01204529f0000aa0dc1841f03dd2c901f81402a06a05304b0ed3a913c1480c701f4d403005035500d0ac00a00401300b0193de1120474b00630662d12e405602844a3d505c0172d22e70e81110180120450000aa0dc1841f03dd2c907101f81406a04b04324302c1032e50900641092b500d1c92250be0bc04933447c0c802844a3d50800662d12e411101800000401300b0120000aa0db1841f33dd2c907122701f8083d02231120093872a75a20194b00060023bd00500a0040130300503550ac00b06306601b0312d12e400d05c0470172d22e705602844a3d50e81110180120450000aa0dc22b01998406102c0400530070dd0be0fd52b0ca0b507404e13706010312d12c0d402512305e00905d22338f0080810a00794fc3d048f0190060023bd0030000054d40300503550ac00a00401300b01702804901b0312d12e402f0332d22e703b03744a3d503f05933447c0e811101800d0450120000aa0dc22b18401998406102c04001905e00805d15038f14419617f0e007509b0780290090db0070be0bc0c81180803871124b00060030000054d40300503550ac00a00401300b04906306601b0312d12e405c04701702f0332d22e705602803b03744a3d503f05933447c0e811101800d0120450000aa0dc22b1841f00198dd52b05304b4d40300503550ac00a00410305e0081500e002901b0312d12e400605d38f17f07802f0332d22e701319609b03b03744a3d514407503f05933447c11101800d00b0450120000aa0db22b1f306f415019ad13c53d40fa13b0f00c70090b201e3003fc02001f01901403e05207002102302b03c04408708607225f2433a14464442d02cf2e63d353c53a29224c3580184b000500a00401300b00d0000aa0a7018adb04e0530770d23270da2c40f80152350dc02a06917334d16634b1a73004f801b0090340463c52d13d41720200730e00fa0f002436f4b000000504403c0234d425f00a00401300b0700862cf24c0520872d029223d1673a035907f0a344453a18b12e4453cf06808844653c03e02b3a13d30140212432e601800d01901f0000aa0a71840208540201750c713b3d42d103408a1ec0034f733538c00f00601036f00000401300b0fa0f002401901f4b003c44653c0233a13d304444453a01801229f0000aa0a71842c90208073bc2a30530770f801503f1d902a0691a730025c0090463c50030054d425f00a0700862cf24c05208703e02b0140212432e600d36f0000040082d60023bd0582d029200601300b0730fa03c44653c0233a13d304444453a0180f002401901f4b00120000aa0a71842c647f0349a904e15e0c30e50f21d12620960950b900920b2724b00050720582d029207c3a03590440764453cf03c0234d425f2cf24c00a00401300b07f0a344453a06808844653c03e02b3a13d300d07d0242432e60180000aa0a71841f302487353d0fa2a71120090b23003fc01f4b000500a00401325f00b07204444453a03c44653c0230700862cf24c05208708e0582d02920bb07c3a03590ae0764453cf03e02b3a1,
0x191501c88500a00b00022b01bc8b00700c0001bd01a8410070003030198010070001bf001805007000073005ab901900400044a017ab8017004000446016b0c00e00400043c00e95d00b00400043a00b92600200400007500c98f00400094b0078ab01f00c0030040001f40049120160df00401c01b00701a0001f49150049fe51a21915c33901600c01f36f01000000300201900701a00b0001f418491400ca193b51d801900701a0120020001f403c8de01f94500b0001ed01c93400b0001eb01b8f300b0001e901a9fb0020190005c4019a4a0020170005c0017b5100200e0005b600e88c00200b0005b400ba43019000481019ba101700047d017ad000e00047300eacf00b00047100bae600800073f019a4f0080005fb018bd300800073b017bd20080005f7015bd10080005f5014bce0080005f1011a9200800073100ea910080005ed00da4c00800072f00bb580080005eb00a8e80080000dc00881117814059f59e34339a39846c46a4d94d74703544464444784770c90a10f52c506d5463a124a2b858f28e2fa2151a12694a047e40206b2471bc3c02b91fb0082431502e50060650900640a91092b504a0c705502741a2da1242773df2181e31e221710f40400901000010005f51b03648b04100100519a19812618f41200a4e02670d54752901760ef53853544a2d22d154e54d54c35c3d52252e71c92e424e0020120450070000db0089241191fe0df0020005d21f300aa320020001ef007ad13ab3d435b17a0c213b0c74390850701200091230f61370fd01e14d5a23fc0022432cf2e624c3580144d40300500a63551110180b600d00533500a00038c00400f0060ac01300b4b001229f0450000aa0028540a817508a0c717213b3d42d103101b0290e000700900200e36f0030000051114d403005035501800d0ac00a00401300b0140450000aa184002adb0e204206c0380f701c03201a0a81750c701d0031112912933ce2e33d13d224f01400e3220fd1371230090020054d403005035501800d0ac00a36f00000401300b0450000aa1843dd007a6909205b07b08252a00751a0fd0930aa0f635b3ab2d13d417a0c213b1e80c71391752dc1c51880083c30e010d0154b00032f93bd0024f733538c00f0060100a61110b64d403005035501800d0ac00a2cf24c44453a3a13d32432e601436f00000401300b00e01204529f0000aa18407100283d13514b11e06e17f0710eb00844322309a01501901e1750c701d03f25c1391c311600600f0035a33bd1114d403005035501800d0ac00a35801436f00000401300b00e0120450000aa1840713dd0158111020ea0af05703a0223d647a33444a0493aa10811204747b0172d21b02e81a40393124b02cf24c2d02923a035903224f3731110183b126c05134c0383ce34a01a3d21750030423d133a01501e35836f00001000401300b3ab2d13d417200e2432e60140000aa1842292c81f00159e028603d2be31e26b06b28413d00809115017e2a30191ec3f40025a33bd4f733538c00f0060102cf24c17536f00000301e35801a3d201c2910383ce0423d11bc0320c701d00e24f0144d403005035501800d0ac00a00401300b01204529f0000aa1843dd4532c901995f13b0000dd3dd22701d9dd0c54ca05b4561ce42520804206c01a1d105d0f20c70e705e1051fc0081502a30004d403005035501800d0ac00a2e33d13d224f2cf24c01400e1ec4f733538c00f00601000401310300b01229f0450000aa1843dd4532c96d258e03901980e0530f20771d00f802a0960691211a70093b401d01904d02d07a58b30a0051114d403005035501800d0ac00a00401300b2913d224f0140450000aa18422b00eb343d605902e03f00d1110180140000aa22b45201dc4a47a03701d03b00d1110180140000aa22b44e019a5e0b80a91e60c70f60270fd5a201401954d24e0e84b000000401300b0a61110b605035501800d0000aa0dc01498406102c0400140070be0fd0ca0b507404e13712d12c0d402512305e00905d22338f0080810a00794fc3d048f01f0060023bd0030000054d40300503550ac00a00401300b01702804901b0312d12e402f0332d22e703b03744a3d503f05933447c0e811101800d0450120000aa0dc184,
0x1998004002000000000ad800700001c00c0010030004480008ef0020060005c30029c2005003000412003ad100600047e006c01000003000557003bd400800600073c00682600b00100006f00181d0080030003dd00393b0080030005f9006a3000101a00600057f0018c701b003000226003a5d0000060003cf00681e00a003000229003a45005003000549006da201c00000003e005bfc000000404003a6908406b1a11f52472152711bc34e3b71c42041cf17e06d08f0b40c700901e02651a1b32304f733538c00f0064d401301136f00001600e01701500d01801b00c00500a00b00300701a00101029f012000184000b8c33500f00642e09d05501121026f26e26d3e21db29f01201900b00c00501a0010001841ba011a694911a134721505b34e1c21d41881432dc1c31980ef51a2d15a34f73d43bd0c90a108f07e13b04a0c701e14c36f3e20090261db00001601a00100400200301201000801401100d00a01b00500c00b0001841ba30101181001c0002cb01080001c00018700080301c00003d00385f01b000]

noncomputable abbrev db_0 : Trie := loadF F_3 c_K_3 .nil
noncomputable def wr_0 : Trie := pRun c_S0 .nil 0 false 0
noncomputable abbrev db_1 : Trie := ovl wr_0 db_0
noncomputable def wr_1 : Trie := pRun c_S1 .nil 0 false 0
noncomputable abbrev db_2 : Trie := ovl wr_1 db_1
noncomputable def wr_2 : Trie := pRun c_S2 .nil 0 false 0
noncomputable abbrev db_3 : Trie := ovl wr_2 db_2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 := by
  have c0 : runW2 (subK wr_0) 12 c_S0 db_0 0 false 0 0 = true := by decide +kernel
  have c1 : runW2 (subK wr_1) 12 c_S1 db_1 0 false 0 0 = true := by decide +kernel
  have c2 : runW2 (subK wr_2) 12 c_S2 db_2 0 false 0 0 = true := by decide +kernel
  have c3 : runW2 (stop2) 12 c_S3 db_3 0 false 0 0 = true := by decide +kernel
  rintro ⟨a, ha⟩
  have h0 := loadF_all a F_3 c_K_3 (t := .nil) trivial ha
  have h1 := ovl_all wr_0 _ (seg_sound a (subK_good a wr_0) c_S0 h0 c0) h0
  have h2 := ovl_all wr_1 _ (seg_sound a (subK_good a wr_1) c_S1 h1 c1) h1
  have h3 := ovl_all wr_2 _ (seg_sound a (subK_good a wr_2) c_S2 h2 c2) h2
  exact seg_sound a (stop2_good a False) c_S3 h3 c3

theorem f_3_eq : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨3, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_6_eq : (fun x : Fin 4 → Bool => f_5 (insertBit ⟨3, by omega⟩ false x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨1, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨1, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 6 ≤ t :=
  LinkN.size_of_unsat2 4 5 f_3 (List.range 16) (by decide) unsat_3
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 4 f_6 t → 6 ≤ t := lower_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_3_eq]; exact lower_3)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_5 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_6_eq]; exact lower_6)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 5 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 5 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_5_eq]; exact lower_5)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 10 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩
    ⟨(fun k : Fin 6 => (16 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (10 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (10 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)

end PEqualNP.Outside.V_meta_99434__k10.Helpers

theorem PEqualNP.Outside.V_meta_99434__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574059699780095512842326769664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574059699780095512842326769664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_99434__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_99434__k10.Helpers.lower_0⟩
