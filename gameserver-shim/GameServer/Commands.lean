/-
GameServer shim for the lean-ios port (D1a in docs/nng4-port-plan.md).

Defines the same surface syntax as lean4game's `GameServer.Commands` with
trivial semantics: `Statement` elaborates to a plain `theorem` (or `example`
when unnamed / already declared), `Hint`/`Branch` are no-op tactics, and all
metadata commands are no-ops. Level files stay byte-identical to upstream
NNG4; the on-device app only needs the theorem statements and the custom
tactics, never the game-server machinery.

Syntax signatures are copied verbatim from
lean4game `server/GameServer/Commands.lean` so parsing matches upstream.
-/
import Lean

namespace GameServer

open Lean Meta Elab Command

/-! ## Game metadata commands (all no-ops) -/

elab "Game" _n:str : command => pure ()
elab "World" _n:str : command => pure ()
elab "Level" _level:num : command => pure ()
elab "Title" _t:str : command => pure ()
elab "Introduction" _t:str : command => pure ()
elab "Info" _t:str : command => pure ()
elab "Image" _t:str : command => pure ()
elab "Conclusion" _t:str : command => pure ()
elab "Prerequisites" _t:str* : command => pure ()
elab "CaptionShort" _t:str : command => pure ()
elab "CaptionLong" _t:str : command => pure ()
elab "Languages" _t:str* : command => pure ()
elab "CoverImage" _t:str : command => pure ()

/-! ## Inventory documentation commands (all no-ops) -/

elab _doc:docComment ? "TacticDoc" _name:ident _inArg?:((" in " str)?) _content:str ? : command =>
  pure ()

elab _doc:docComment ? "TheoremDoc" _name:ident "as" _displayName:str
    _inArg?:((" in " str)?) _content:str ? : command =>
  pure ()

elab _doc:docComment ? "DefinitionDoc" _name:ident "as" _displayName:str
    _inArg?:((" in " str)?) _template:str ? : command =>
  pure ()

elab _doc:docComment ? "LemmaDoc" _name:ident "as" _displayName:str "in" _category:str
    _content:str ? : command =>
  pure ()

elab "NewTactic" _args:ident* : command => pure ()
elab "NewHiddenTactic" _args:ident* : command => pure ()
elab "NewTheorem" _args:ident* : command => pure ()
elab "NewDefinition" _args:ident* : command => pure ()
elab "NewLemma" _args:ident* : command => pure ()
elab "DisabledTactic" _args:ident* : command => pure ()
elab "DisabledTheorem" _args:ident* : command => pure ()
elab "DisabledDefinition" _args:ident* : command => pure ()
elab "DisabledLemma" _args:ident* : command => pure ()
elab "OnlyTactic" _args:ident* : command => pure ()
elab "OnlyTheorem" _args:ident* : command => pure ()
elab "OnlyDefinition" _args:ident* : command => pure ()
elab "OnlyLemma" _args:ident* : command => pure ()
elab "TheoremTab" _category:str : command => pure ()
elab "LemmaTab" _category:str : command => pure ()

def Parser.dependency := Lean.Parser.sepBy1Indent Lean.Parser.ident "→"

elab "Dependency" _s:Parser.dependency : command => pure ()
elab "MakeGame" : command => pure ()

/-! ## Statement -/

syntax preambleArg := atomic("(" &"preamble" ":=" withoutPosition(Lean.Parser.Tactic.tacticSeq) ")")

/-- Build `example <optDeclSig> <declVal>` from a `declSig`. -/
private def mkExampleCmd (sig : TSyntax ``Lean.Parser.Command.declSig)
    (val : TSyntax ``Lean.Parser.Command.declVal) : CommandElabM (TSyntax `command) := do
  let optSig : TSyntax ``Lean.Parser.Command.optDeclSig :=
    ⟨mkNode ``Lean.Parser.Command.optDeclSig #[sig.raw[0], mkNullNode #[sig.raw[1]]]⟩
  `(command| example $optSig:optDeclSig $val:declVal)

/-- Shimmed `Statement`: a named statement becomes a plain `theorem`; an
unnamed one (or one whose name already exists in the environment, matching
upstream GameServer behaviour) becomes an `example`. The optional preamble
tactic sequence is ignored (unused by NNG4). -/
elab doc:docComment ? attrs:Lean.Parser.Term.attributes ?
    "Statement" statementName:ident ? _preamble:preambleArg ?
    sig:declSig val:declVal : command => do
  match statementName with
  | some name =>
    let fullName := (← getCurrNamespace) ++ name.getId
    if (← getEnv).contains fullName then
      logWarningAt name (m!"Environment already contains {fullName}! Only the existing " ++
        m!"statement will be available in later levels.")
      elabCommand (← mkExampleCmd sig val)
    else
      elabCommand (← `(command| $[$doc]? $[$attrs:attributes]? theorem $name $sig $val:declVal))
  | none =>
    elabCommand (← mkExampleCmd sig val)

/-! ## Proof-side tactics -/

syntax hintArg := atomic(" (" (&"strict" <|> &"hidden") " := " withoutPosition(term) ")")

/-- Shimmed `Hint`: parses (and ignores) the hint message. -/
elab (name := Hint) "Hint" _args:hintArg* _msg:interpolatedStr(term) : tactic => pure ()

/-- Shimmed `Branch`: the alternative proof branch is parsed but not executed. -/
elab (name := Branch) "Branch" _t:Lean.Parser.Tactic.tacticSeq : tactic => pure ()

/-- Shimmed `let_intros` (inserted by upstream `Statement`; a no-op here). -/
macro "let_intros" : tactic => `(tactic| skip)

end GameServer
