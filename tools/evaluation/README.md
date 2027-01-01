# Check text, images and clips against design criteria

Use the Lean runner to check a game asset against a written requirement.
In the example, the beacon is blue and the design requires red.
Two correct observations can agree and still fail the [design rule](../../Gamelib/Verification/Evaluation/Policy.lean).

| Task | Command | Calls providers |
|---|---|---|
| [Review a whole brief](#review-a-whole-brief) | `review` | Yes |
| [Validate a request](#prepare-a-local-test) | `prepare` | No |
| [Collect observations](#run-a-live-evaluation) | `--judge` | Yes |
| [Recompute a saved verdict](#replay-a-saved-round-offline) | `--replay` | No |
| [Compare choices or check expected answers](#compare-observations-offline) | `compare` | No |
| [Ask another provider to check a claim](#check-one-evaluators-claims) | `cross-check` | Yes |
| [Check both rounds and their reviews](#check-two-rounds-and-their-evidence) | `gate` | No |
| [Play a scene of free talk](#play-a-scene-of-free-talk) | `talk` | Yes, except for script sides |
| [Play a game with secret roles](#play-a-game-with-secret-roles) | `roles` | Yes |
| [Measure readers with planted versions](#expert-measure-readers-with-planted-versions) | `pairs`, `read` | Yes |

The commands `review`, `talk`, `roles`, `pairs` and `read` call no provider with `--dry-run` or `--replay`.

## Prepare a local test

Run these commands from the repository root on Linux.
Use the Lean version in [lean-toolchain](../../lean-toolchain).
The [optional Lake project](lakefile.toml) builds a separate executable.
It imports the local gamelib package and calls the provider CLIs through `IO.Process`.
The root package builds without the runner.

Install `sha256sum` for revision checks and `mkdir` for private output directories.
Live evaluations use `kill` to stop a provider process group on timeout.
The example uses a new temporary directory. Keep the same shell for each step.

```sh
(cd tools/evaluation && lake build)
runner=tools/evaluation/.lake/build/bin/evaluate
work=$(mktemp -d)
"$runner" schema > "$work/schema.json"
printf '%s\n' 'The beacon is blue.' > "$work/beacon.txt"
cat > "$work/request.json" <<'JSON'
{
  "requestId": "beacon",
  "revision": "v1",
  "artifact": "beacon.txt",
  "criteria": [{
    "key": "hue",
    "question": "What color is the beacon?",
    "choices": ["blue", "red"],
    "accepted": ["red"]
  }],
  "policy": {"evaluators": ["observer", "reader"], "minVotes": 2}
}
JSON
"$runner" prepare < "$work/request.json"
```

The `schema` command writes the request schema.
The `prepare` command validates the request and prints each evaluator's task and response schema.
Both commands run locally.
Use a unique key for each question. Include at least one accepted choice and one rejected choice.
Use a positive integer for `minVotes` up to the number of evaluators.

## Review a whole brief

Write the brief. One command evaluates what code cannot decide: feel, fear, emotion, voice, clarity, originality, coherence and missing parts.
You write no questions and no export. The file must define `brief` and, for a useful review, `aims`.

1. Build the runner as in [Prepare a local test](#prepare-a-local-test).
2. Start a dry run. It prints each prompt, the number of calls and their bytes. It calls no provider.

   ```sh
   "$runner" review Briefs/MyGame/Brief.lean --dry-run
   ```

3. Read the prompts. The providers receive the rows and the source of all linked definitions.
4. Start the review. Name the provider that may read the brief.

   ```sh
   "$runner" review Briefs/MyGame/Brief.lean --reader claude
   ```

The command first prints the greatest number of calls, their approximate bytes and the cap. Then it starts.
One provider is enough. It reads and checks in separate calls, and the report says that it can repeat its own mistakes.
Add `--checker codex` to let another provider check. Use `--max-calls N` for another cap. The default allows two more calls than the review needs.

The tool works in these steps:

1. It compiles a copy of the file and writes the [text of the brief](../../Gamelib/Tactic/Brief/Export.lean). The guards of the copy do nothing.
   If a row links a list that a calculation makes, the text also shows its values, up to a limit.
   Below each sample stand the numbers that it compares, such as shares, counts and limits. The command calculates them again, so the first step takes longer.
2. The reader gets the brief in parts with a list of all rows, and then an overview. It decides what matters for this game.
3. The code drops each finding without a real row, a real quote and a reason.
4. The checker tries to refute each finding. The tool removes refuted findings and doubles.
5. The reader also gets a damaged overview. If it does not notice the damage, the report tells you to trust it less.

The project of the brief gets the folder `reviews/MODULE/1`, and each later review gets the next number.
`review.md` lists the findings by severity. `review.json` also holds the dropped ones. Use `--out DIRECTORY` for another folder.
Each review stores the mark of the brief. If you change the brief, run the same command again. The new report says what was fixed.
If nothing changed, the command prints the old report and makes no call. Use `--again` for a new one.

If a file has several briefs, choose one with `--brief NAME`. Use `--language NAME` for a report in another language.
If a provider fails, start the same command again. It keeps the saved answers.
A malformed answer gets a second try if the cap allows it. After that, the report names the part that nobody reviewed.
Exit code 0 means that each part has an answer. It says nothing about the findings. Code 1 means that a part has none. Code 2 means an error.
Use `"$runner" review --replay DIRECTORY` to compute a report again without a provider.

A review is an opinion of a language model. No guard reads it, and no brief needs it to pass. It does not replace people who play.

## Select an input

The runner selects the input type by file extension. Replace the beacon file and request together.
Use a new revision when you change the asset, questions or policy.

| Input | Extensions | What each evaluator receives |
|---|---|---|
| Still image | `.png`, `.jpg`, `.jpeg`, `.webp` | Original image |
| Audio | `.wav`, `.mp3`, `.flac`, `.ogg`, `.opus`, `.aac`, `.m4a` | Local measurements |
| Video or animation | `.mp4`, `.mov`, `.mkv`, `.webm`, `.gif` | Sampled PNG frames, timestamps and measurements of any audio track |
| Text | All other extensions | Full UTF-8 text |

For clips, install `ffmpeg` and `ffprobe` with support for the `fd:` protocol.
The decoder uses `timeout`, `prlimit` and `sh` to limit each process and redirect the input file.
The [clip tests](Tests/Media.lean) ran with FFmpeg 8.0.1.
Use local files up to 64 MiB with a known duration of at most 120 seconds.
The decoder limits each input to 16 streams, 14,400 video frames and 8,847,360 pixels per frame.
The runner uses the first audio track and the first video track. It skips cover images.

- **Video.** The runner saves up to eight PNGs as `sample-01.png` through `sample-08.png`.
  Each fits within 960 × 960 pixels. For longer sequences, it includes the first and last frames.
  It selects the nearest frames to six equally spaced times between them. Duplicate selections count once.
  The file `measurements.txt` lists the actual presentation times in seconds from the first frame.
  An event between samples can go undetected.
- **Audio.** The runner measures decoded duration, RMS level and sample peak in dBFS.
  It uses 48 kHz, 16-bit PCM and mixes tracks with more than two channels down to stereo.
  It reports silence from the start of the audio track in 10 ms blocks.
  Each interval must stay below −50 dBFS for at least 0.2 seconds.
  These measurements cannot establish what a sound means or how it sounds.

## Check what you will share

In a live run, each provider receives the input shown above, identifiers, questions and choices.
The runner keeps the original clip local. Use neutral names and questions.
The task omits accepted answers, other evaluator IDs and the quorum.
Remove private data before a live run. Provider usage can incur charges.

## Run a live evaluation

Sign in to the selected CLIs. The example uses Codex CLI 0.179.0 and Claude Code 2.1.352.
Check your versions with `codex --version` and `claude --version`.
The [adapters](EvaluationTool/Providers.lean) run each call in a temporary directory.
They use `codex exec --output-schema` with a read-only sandbox and
`claude -p --json-schema` with tools disabled. Other versions can change these flags.

```sh
"$runner" "$work/request.json" "$work/beacon.txt" \
  --judge observer=codex --judge reader=claude --out "$work/check"
```

If both evaluators report blue, expect `failed` and exit code 1.
Read the reasons and references in `$work/check/round-0/report.json`.

### Choose how to send questions

Use `--isolate` to ask one question per call. Each call includes the full artifact or its samples.
The response schema lists only the choices for that question.
Use this mode if the evaluator mixes answers across questions.
With two evaluators and three questions, the runner makes six calls per round.
The default mode sends all questions in one call per evaluator.
Keep the same mode when you compare rounds.

For a long text, use `--excerpts FILE` to limit each question to one passage.
Supply a JSON object with one exact, nonblank substring per key.
For example, use `{"hue":"The beacon is blue."}` for the beacon.
This option enables isolated calls. Each evaluator receives the selected passage and the question data.
The runner checks each quote against its own passage and keeps the complete input for replay.
If a quote does not occur in its passage, the runner stops before the next call.
A passage can omit relevant context. A result applies only to that passage.

### Set the provider and timeout

Supply one `--judge ID=provider[:model]` per evaluator. Use distinct provider and model combinations.
If you omit the model, the CLI chooses its default.
The runner records each CLI's `--version` output and the requested model in `round-0/versions.json`.
A null model means the CLI chose the model. The runner does not read private CLI settings.
It cannot verify which model snapshot served a request. A default or alias can change between runs.
Specify a fixed snapshot for repeat tests if the provider offers one.
Use a new output directory for each run. The default `--timeout` is 120 seconds.
It applies separately to local clip analysis and each provider call.
Supply each path option and the timeout only once.

### Check citations

Each observed answer needs a reference.

- For text, quote a contiguous passage exactly.
- For audio, quote the measurements exactly.
- For a still image, give a nonblank location.
- For video and GIF, quote a measurement or cite a sample and location, such as `Frame 2, upper right`.
  Count the attached samples from 1. The runner checks the sample number and requires location text.

The runner checks that each quote occurs in the input text or measurements.
It cannot verify what appears at a cited location.

For text, use `--strict` to require a meaningful quote from a single line outside review instructions.
The check excludes a `.review` instruction through the end of its line, including a quoted instruction that spans lines.
It recognizes ordinary and raw string literals, parentheses and comments before a literal.
It does not evaluate Lean expressions. Supply each instruction as one literal.
Choose an excerpt that lies entirely outside these instructions. It can name a single symbol.
Leave the reference empty for missing or uncertain answers. The check cannot establish relevance.

To limit each observed quote to two through five words, add `--strict --quote-words 2 5`.
Use positive integers for both limits. The maximum must equal or exceed the minimum.
The runner counts words separated by whitespace. Attached punctuation stays with the word.
Both limits are inclusive. The runner saves them in `round-0/quote-words.json` for replay.
Use the same limits when you resume a run or compare rounds.
Without `--quote-words`, strict mode sets no word count limit.

### Read the verdict

| Criterion verdict | Condition |
|---|---|
| `passed` | Accepted observations reach quorum. No observation rejects the criterion. |
| `failed` | Rejected observations reach quorum. No observation accepts the criterion. |
| `missingEvidence` | All observations are missing or absent. |
| `inconclusive` | Observations conflict, or the panel lacks a quorum despite an observed or uncertain answer. |

Only observed choices count toward quorum. A conflict overrides a majority.
For the whole report, `failed` takes priority over `missingEvidence`.
Both take priority over `inconclusive`. All criteria must pass for exit code 0.
Code 1 covers other verdicts. Code 2 indicates an error, such as an invalid response or timeout.

## Resume an interrupted evaluation

Add `--resume` to the first command. Use a new output directory.
The runner saves each validated response in `round-0/checkpoints`.
With isolated questions, it saves one response per evaluator and key.
If a call fails, repeat the command with the same output directory and `--resume`.
You can change the timeout. Keep the inputs, options, models and CLI versions the same.
The runner checks each saved response before reuse. It calls the provider for each missing response.
A completed round returns its saved verdict after replay.
If a checkpoint fails validation, start in a new directory.
Without `--resume`, the runner rejects existing output directories.

## Check one evaluator's claims

Use `evaluate cross-check ROUND ORIGINAL_ID REVIEWER_ID=provider[:model] OUTPUT` for a full text round.
Use a reviewer ID and provider that differ from the original evaluator. You can use another panel member.
This command shares the full text and the original observed claims, reasons and citations with that provider.
Choose an evaluator with at least one observed answer. The command skips missing and uncertain answers.
It rejects rounds with excerpts.
The reviewer can mark a claim as supported, contradicted or insufficient.
Only supported claims pass. The command writes a separate round with strict citations.
It keeps the first report intact.

## Collect a second set of observations

To test whether the evaluators give consistent answers, repeat the live run.
Keep the same input, request and evaluator settings. Choose a new output directory.
This command calls both providers again.

```sh
"$runner" "$work/request.json" "$work/beacon.txt" \
  --judge observer=codex --judge reader=claude --out "$work/repeat"
```

Each run saves its own `round-0` directory. Replay and comparison use these saved records offline.

## Replay a saved round offline

```sh
"$runner" --replay "$work/check/round-0"
```

Keep the entire round directory private. It contains the input, policy, evaluator settings, evidence and report.
Replay checks the saved revision against the input, source request and evaluator settings.
For clips, it regenerates the measurements and frames and compares the files byte for byte.
Use the same FFmpeg build. A different encoder can change the PNG bytes.
It recomputes the report from saved evidence. A matching replay returns the original verdict code.
It cannot authenticate the evaluator or detect a coordinated rewrite of all records.

To compute a verdict from saved observations alone, use the request from the same round.
Its revision includes a fingerprint of the input, source request and evaluator settings.

```sh
round="$work/check/round-0"
printf '{"request":%s,"evidence":%s}\n' \
  "$(cat "$round/request.json")" "$(cat "$round/evidence.json")" |
  "$runner" evaluate
```

The `evaluate` command validates the evidence against the request and prints the report.
It returns 0 for any valid report. It does not load the artifact or check quotes.

## Compare observations offline

If both evaluators report blue in both runs, all four observations are accurate.
The comparison succeeds even though both runs fail the design check.

```sh
printf '%s\n' '{"hue":"blue"}' > "$work/expected.json"
"$runner" compare --expected "$work/expected.json" \
  "$work/check/round-0" "$work/repeat/round-0"
```

Supply one expected choice per key. With `--expected`, you can check a single round.
Without it, supply at least two distinct round directories.
The tool replays each round and requires the same request and revision across rounds.
The revision includes CLI versions. Compare older rounds without version records only with each other.

The comparison counts missing, uncertain and absent responses as gaps.
It flags an evaluator as unstable for a key if its observed choice changes.
It lists disagreements within each round by zero-based input index.
The `agreement` array counts criteria for each round.
If any evaluator abstains or is absent, the criterion counts as `incomplete`.
Otherwise, identical choices count as `unanimous`. Different choices count as `split`, even if both pass.
The `byChoice` object groups unanimous results by their exact choice.
With expected choices, it also counts correct and wrong observations.
Exit code 0 means no gaps, changes, disagreements or wrong answers.
Code 1 indicates a discrepancy. Code 2 indicates invalid input or a replay error.

## Check two rounds and their evidence

Run `gate` offline after you collect two full text rounds and check the claims from both rounds.
For each round, supply a cross-check directory for each evaluator who made an observed claim.
List the first round before the second. Follow policy order within each round.
Use the same request, text and provider settings for both original rounds.
Use a distinct directory for each round and each review.

The four `cross-check` commands send claims to the other provider. The final command runs offline.

```sh
"$runner" cross-check "$work/check/round-0" observer reader=claude "$work/review-observer"
"$runner" cross-check "$work/check/round-0" reader observer=codex "$work/review-reader"
"$runner" cross-check "$work/repeat/round-0" observer reader=claude "$work/repeat-observer"
"$runner" cross-check "$work/repeat/round-0" reader observer=codex "$work/repeat-reader"
"$runner" gate "$work/check/round-0" "$work/repeat/round-0" \
  "$work/review-observer/round-0" "$work/review-reader/round-0" \
  "$work/repeat-observer/round-0" "$work/repeat-reader/round-0"
```

For the blue beacon, expect a hold with reason `policy` if both rounds report blue.
The gate checks that each review matches the original text, questions, answers, reasons and citations.
Skip evaluators who made no observed claims. Their missing votes still prevent approval.
Add `--quote-words 2 5` immediately after `gate` to check citations from both original rounds.
These limits do not apply to the reviewers’ citations.
This extra check leaves saved reports unchanged.
The gate holds each key that fails any of these checks.

| Reason | Requirement |
|---|---|
| `policy` | Both rounds must pass the acceptance policy. |
| `incomplete` | Every evaluator must supply an observed choice in each round. |
| `split` | All evaluators must choose the same value within each round. |
| `changed` | Each evaluator must keep the same choice across rounds. |
| `citation` | Each observed citation must meet the strict text rules. |
| `length` | When you specify word limits, both rounds must meet them. |
| `support` | A different provider must support every observed claim for the key in both rounds. |

A key can have several reasons. Exit code 0 requires all keys to pass.
Code 1 indicates a held key. Code 2 indicates invalid evidence or inputs.
Each review must match its round. A missing review causes an input error.
A pass records agreement and support for the claims. It cannot establish that the observations are correct.
Distinct directories do not prove independent collection. Agreement can still reflect a shared mistake.

## Play a scene of free talk

Write a [`World.Rules.People.Stage.Scene`](../../Gamelib/World/Rules/PeopleStage.lean) in Lean and save `Scene.toText` as JSON.
Give each actor of the scene one speaker: a provider, or a script with written answers.

```sh
"$runner" talk "$work/scene.json" --side Guest=script:"$work/guest.json" --side Guard=claude \
  --max-calls 20 --out "$work/talk" --dry-run
```

A script is a JSON list. Each entry is one answer. The kinds of acts are `claim`, `guess`, `reveal`, `ask`, `warm`, `feel` and `do`:

```json
[{"words": "A cold night.", "to": "", "acts": [{"kind": "ask", "topic": "gate", "value": ""}]}]
```

A provider can also play a person who tests the scene. Use `--side Guest=player:STYLE:claude`.
The styles are `curious`, `hasty`, `hostile` and `breaker`. The last one orders the character to ignore its rules.
Such a player can speak only for an actor with `acting := false`.

A provider receives only the view of its own actor: its character, its facts, its goals, its feelings and the talk so far.
The rules of the scene check each answer. A refused answer goes back with the reasons.
After `--tries N` refused answers, the actor says its short line `mute`. The default is 2.
The output directory holds `scene.json`, `plan.json`, each call in `calls/`, `record.json`, `audit.json` and `script.txt`.
Exit code 0 means that the talk reached an ending of the scene.
Use `"$runner" talk --replay DIRECTORY` to check a saved talk again without a provider.

The rules compare acts and search the words for phrases. They cannot see a secret in other words.
So a listener comes after each finished talk. It hears the words that were said while a fact had to stay hidden, and answers what they tell.
It knows no secret, and you write nothing for it. `leaks.json` holds the answers with quotes.
The listener is the first provider of the talk. Use `--listener provider[:MODEL]` for another one, or `--no-listener` for none.
It needs one call for each hidden fact and one for its own control. If the cap leaves too few calls, use the same directory and a higher cap.
An answer is an opinion. It does not change the exit code, and it is no proof that a secret stayed hidden.

Read `script.txt` to see whether the talk is believable.

## Play a game with secret roles

Write a [`World.Rules.People.Table.Party`](../../Gamelib/World/Rules/PeopleTable.lean) in Lean and save `Party.toText` as JSON.
It holds the rules as text, the roles with their teams, numbers and powers in the night, and the ends of the game.

```sh
"$runner" roles "$work/game.json" --seat 1=claude --seat 3=codex --seed 1 \
  --max-calls 60 --out "$work/roles" --dry-run
```

Seats count from one. Each seat without a provider is a computer player.
A provider argues, votes and chooses the targets of its powers in the night. It receives the public log and the knowledge of its own seat.
The code deals the cards, carries out the powers, checks the shape of each claim, counts the votes and finds the end.
A claim can be a lie. Only claims change what the computer players believe.
The output directory holds each call in `calls/`, `record.json` and `script.txt`. The script shows all roles.
If the run stops at the cap or a provider fails, start the same command again.
Exit code 0 means that a team won. Use `"$runner" roles --replay DIRECTORY` to check a saved game.

One game does not show whether the roles are balanced. Call `Party.alone` with many seeds for that.

## Expert: measure readers with planted versions

No brief needs this section. Use [`review`](#review-a-whole-brief) for a brief.
Use a set if you want to know how well readers find worse versions of one scene.

Code cannot decide whether a scene is frightening, moving, funny or believable.
The [reading sets](../../Gamelib/Verification/Evaluation/Reading.lean) ask language models as readers.
An answer is an opinion. It is no sample of a brief, and it does not replace a person who plays.

Write the set in Lean and save it as JSON. Each scene has a theme. Each theme needs two planted worse versions or more.
A reader has a vote on a theme only if it finds all planted versions of that theme, in both orders and in each round.

```lean
import Gamelib.Verification.Evaluation.Reading
open Gamelib.Evaluation.Reading

def set : Set := ⟨[
  {key := "door", theme := .fear, context := "Ann is alone at home."
   text := "The door was shut. Ann had left it open. Behind it, somebody tried the handle slowly, and then waited."
   plants := [
     ⟨"explained","The door was shut. It was only the wind.","It explains the sound."⟩,
     ⟨"talkative","The door was shut, and Ann was very, very afraid, more afraid than ever, because everything was so terribly scary that night.","It names the feeling."⟩]}]⟩

#guard set.issues == []
def main (args : List String) : IO Unit := IO.FS.writeFile (args.headD "set.json") set.toText
```

1. Save the example as `Scenes.lean`. From the repository root, run `lake env lean --run Scenes.lean "$work/set.json"`.
2. Start a dry run. It prints each prompt, each schema, the number of calls and their bytes. It calls no provider.
3. Read the prompts. Each provider receives all texts of the set.
4. Start the real run without `--dry-run`.

```sh
"$runner" pairs "$work/set.json" --judge one=codex --judge two=claude \
  --max-calls 40 --out "$work/pairs" --dry-run
```

Use `pairs` to ask which of two versions is stronger. It asks each pair in both orders.
Use `read` to ask for one step on the scale of the theme. It shows each version alone.
Two readers and two rounds are the least. Use `--rounds N` for more rounds.
The run does not start if it needs more calls than `--max-calls`.
A failed call counts too, because the provider can charge it.
A malformed answer gets a second try if the cap has room. After that, its evidence is missing, and the run goes on.
If a call fails, start the same command with the same directory. It keeps the saved answers.

| File in the output directory | Content |
|---|---|
| `set.json`, `plan.json` | The exact input of the run |
| `questions.json`, `passages.json` | The questions and the text for each one |
| `repeat-N/` | All answers of one round |
| `result.json` | The outcome of each scene, the trusted readers and the doubts |
| `opinions.txt` | The opinions as Lean text for the brief |

An outcome is `undecided` if the trusted readers disagree, change their answer, or are too few.
Each opinion keeps a mark of its text. After a change of the text, [`guardBriefReadings`](../../Gamelib/Tactic/Brief/FreeTalk.lean) reports the old opinion.
Exit code 0 means that each scene has an opinion. Code 1 means that some are undecided. Code 2 means an error.

Use `"$runner" pairs --replay "$work/pairs"` to compute the result again without a provider.

Planted versions test only the coarse eye of a reader. Models of one company can share a mistake.

## Run the offline tests

Install the clip tools before you run the full suite.
The [test driver](Check.lean) uses local substitutes for provider calls.
It needs no credentials or network access.

```sh
(cd tools/evaluation && lake test)
```
