import Gamelib.Interaction.Menu
import Gamelib.Presentation.Localization
import Gamelib.Tactic.Brief.Interfaces
import Gamelib.Tactic.Brief.Probe

/-!
# Undertow Signal | The interface of a role-playing game

A night crew runs a pirate radio in a harbor town and guides lost ships home. The interface looks like signal flags and torn tide tables: slanted plates, pennants, one coral
color for the choice of the player, and titles that lean against the text. A picture of the radio host stands behind the plates.

The picture is 1080 units high on each device, and only its width changes. The game counts 60 ticks in a second. The checks compare numbers. A designer must judge the style, a prototype
must show the motion, and players must tell whether the menu is fun.
-/
namespace GamelibTest.UndertowSignal
open Gamelib Menu Gamelib.DesignDoc

/-! ## Style -/

def t {A : Type} (name : String) (value : A) (means : String) : Token A := ⟨name,value,means⟩
def style : Style where
  colors := [t "ink" ⟨14,14,26⟩ "a plate that carries text",t "paper" ⟨250,244,226⟩ "text on a dark plate, and the plate of an explanation",t "coral" ⟨255,120,92⟩ "the choice of the player",
    t "brass" ⟨255,206,84⟩ "money, dates and rewards",t "tide" ⟨16,74,92⟩ "the ground of the menu",t "deep" ⟨30,34,88⟩ "the ground of the crew pages",
    t "dusk" ⟨88,34,84⟩ "the ground of a fight",t "slate" ⟨52,60,74⟩ "a locked thing",t "fog" ⟨58,66,44⟩ "the ground of the town",t "loss" ⟨236,72,112⟩ "loss of health or of a thing"]
  faces := [t "shout" {size := 128, narrow := 31/50, least := 3} "the name of the place",t "head" {size := 64, narrow := 3/5, least := 3} "numbers and names that matter now",
    t "body" {size := 40, narrow := 14/25} "entries and sentences",t "note" {size := 32, narrow := 14/25} "buttons and small facts"]
  turns := [t "level" 0 "text that the player reads often",t "kick" (-1/25) "the name of the place",t "nod" (1/40) "a voice"]
  gaps := [t "row" 76 "one entry",t "jump" 36 "the step of the selected entry",t "lean" 24 "the slant of a plate"]
  times := [t "slide" 8 "a plate comes in",t "step" 1 "the wait between two plates",t "wipe" 24 "a change of the place",t "hold" 10 "the shortest life of a picture"]
  sounds := [t "tick" 4 "the cursor moves",t "flag" 10 "a page opens",t "fold" 8 "a page closes",t "horn" 18 "something is done",t "thud" 9 "the game refuses"]
def look : Look := style.look
def g (n : String) : Rat := style.gap n
/-- Colors that a player must tell apart without help. Each loss of health also has a sign in its text. -/
def rivals : List (String × String) := [("coral","ink"),("coral","tide"),("coral","deep"),("coral","dusk"),("loss","paper"),("slate","coral"),("brass","loss")]

/-! ## Words. The columns are English, German, Korean and Japanese. A native speaker must review them. -/

inductive Lang where | en | de | ko | ja deriving Repr, BEq, DecidableEq, Hashable
def langs : List Lang := [.en,.de,.ko,.ja]
def table : List (String × String × String × String × String) := [
  ("game","UNDERTOW SIGNAL","UNDERTOW SIGNAL","언더토 시그널","アンダートウ信号"),("continue","Continue the night","Die Nacht fortsetzen","밤을 이어서","夜を続ける"),("new","New game","Neues Spiel","새 게임","はじめから"),
  ("settings","Settings","Einstellungen","설정","設定"),("quit","Quit","Beenden","끝내기","終了"),
  ("date","Wed 28 November","Mi., 28. November","11월 28일 수요일","11月28日 水曜日"),("time","Late night","Späte Nacht","깊은 밤","深夜"),("goal","Find the ferry without lights","Finde die Fähre ohne Lichter","불 꺼진 배를 찾아라","灯りのない船を探せ"),
  ("pause","ON AIR","AUF SENDUNG","방송 중","放送中"),("items","Items","Gegenstände","아이템","持ち物"),("skills","Skills","Fähigkeiten","기술","スキル"),("crew","Crew","Mannschaft","동료","仲間"),("gear","Gear","Ausrüstung","장비","装備"),
  ("bonds","Bonds","Bindungen","인연","きずな"),("chart","Sea chart","Seekarte","해도","海図"),
  ("tonic","Kelp tonic","Seetang-Stärkungsmittel","다시마 강장제","昆布の強壮薬"),("tabs","Desalting tablets","Entsalzungstabletten","담수화 알약","海水の脱塩剤"),("flare","Red flare","Rote Signalfackel","붉은 신호탄","赤い発煙筒"),
  ("rope","Tarred rope","Geteertes Tau","타르 밧줄","タールの縄"),("tea","Night watch tea","Nachtwachentee","야간 당직 차","夜番のお茶"),("fuse","Spare fuse","Ersatzsicherung","예비 퓨즈","予備のヒューズ"),
  ("tonic+","Gives back 120 health to one person. Tastes like a pier.","Gibt einer Person 120 Leben zurück. Schmeckt nach Steg.","한 명의 체력을 120 회복한다. 부두 맛이 난다.","一人の体力を120回復する。桟橋のような味がする。"),
  ("none","The bag is empty. Look in the lockers of the pier.","Die Tasche ist leer. Sieh in den Spinden am Pier nach.","가방이 비어 있다. 부두 사물함을 살펴보자.","かばんは空だ。桟橋のロッカーを調べよう。"),
  ("arc","Arc lamp","Bogenlampe","아크등","アーク灯"),("howl","Fog howl","Nebelgeheul","안개 울음","霧の遠吠え"),("undertow","Undertow","Sogströmung","역조","引き波"),("calm","Calm water","Stilles Wasser","고요한 물","静かな水"),
  ("arc+","Lightning on one enemy. Opens a weak point if the enemy fears light.","Blitz auf einen Gegner. Öffnet eine Schwachstelle, wenn er Licht scheut.","적 하나에게 번개를 내린다. 빛에 약한 적은 빈틈을 보인다.","敵一体に稲妻を落とす。光に弱い敵はすきを見せる。"),
  ("mara","Mara","Mara","마라","マーラ"),("odd","Oddvar","Oddvar","오드바르","オッドヴァル"),("bea","Beatrix","Beatrix","베아트릭스","ベアトリクス"),("ren","Ren","Ren","렌","レン"),
  ("crew+","Radio host. Talks first and thinks later.","Moderatorin. Redet zuerst und denkt später.","라디오 진행자. 말이 생각보다 빠르다.","ラジオの司会者。考えるより先に話す。"),
  ("hook","Boat hook","Bootshaken","갈고리 장대","ボートフック"),("coat","Oilskin coat","Ölzeugmantel","방수 외투","防水コート"),("whistle","Brass whistle","Messingpfeife","놋쇠 호루라기","真鍮の笛"),
  ("hook+","Attack 128 → 164. Good against shells.","Angriff 128 → 164. Gut gegen Panzer.","공격 128 → 164. 껍데기에 강하다.","攻撃 128 → 164。殻に強い。"),
  ("bonds+","Oddvar is free tonight. He waits at the crane.","Oddvar hat heute Nacht Zeit. Er wartet am Kran.","오늘 밤 오드바르가 한가하다. 크레인에서 기다린다.","今夜オッドヴァルは空いている。クレーンで待つ。"),
  ("pier","Old pier","Alter Pier","옛 부두","古い桟橋"),("crane","Crane yard","Kranhof","크레인 마당","クレーン場"),("light","Lighthouse","Leuchtturm","등대","灯台"),("wreck","Wreck","Wrack","난파선","難破船"),
  ("chart+","The ferry was last seen here at two in the morning.","Hier wurde die Fähre zuletzt gesehen, um zwei Uhr nachts.","새벽 두 시, 배가 마지막으로 보인 곳이다.","午前二時、船が最後に見えた場所だ。"),
  ("reason","The storm has closed the wreck until Friday.","Der Sturm sperrt das Wrack bis Freitag.","폭풍 때문에 금요일까지 난파선에 갈 수 없다.","嵐のため、金曜日まで難破船には行けない。"),
  ("size","Text size","Textgröße","글자 크기","文字の大きさ"),("motion","Motion","Bewegung","움직임","動き"),("hold","Hold buttons","Tasten halten","버튼 유지","長押し"),("speed","Text speed","Texttempo","글자 속도","文字の速さ"),("auto","Auto text","Automatischer Text","자동 진행","自動送り"),
  ("large","large","groß","크게","大"),("calm-","calm","ruhig","차분하게","控えめ"),("toggle","press once","einmal","한 번 누름","一度押す"),("slow","slow","langsam","느리게","遅い"),("off","off","aus","꺼짐","オフ"),
  ("settings+","Calm motion shows each page at once and keeps the plates still.","Ruhige Bewegung zeigt jede Seite sofort und lässt die Flächen still.","차분한 움직임은 화면을 바로 보여 주고 판을 멈춘다.","控えめな動きでは、画面がすぐに出て、板は動かない。"),
  ("strike","Strike","Angriff","공격","攻撃"),("guard","Guard","Abwehr","방어","防御"),("swap","Swap","Wechsel","교대","交代"),("again","Again","Nochmal","다시","もう一度"),("flee","Flee","Flucht","도주","逃げる"),
  ("enemy","Lantern crab","Laternenkrabbe","등불게","灯籠ガニ"),("elder","Drowned bell","Ertrunkene Glocke","가라앉은 종","沈んだ鐘"),("weak","Weak: light","Schwach: Licht","약점: 빛","弱点：光"),("turn","Next: Beatrix","Danach: Beatrix","다음: 베아트릭스","次：ベアトリクス"),
  ("line","You are listening to the only station that answers. Say your name, say your ship, and look for the green light.","Ihr hört den einzigen Sender, der antwortet. Nennt euren Namen, nennt euer Schiff und sucht das grüne Licht.",
    "대답하는 방송은 여기뿐이야. 이름과 배를 말하고, 초록 불빛을 찾아.","返事をする放送局はここだけだ。名前と船の名を言って、緑の光を探してくれ。"),
  ("c1","Ask for the name of the ship","Nach dem Schiffsnamen fragen","배 이름을 묻는다","船の名をたずねる"),("c2","Play a song and wait","Ein Lied spielen und warten","노래를 틀고 기다린다","曲を流して待つ"),("c3","Say nothing","Nichts sagen","침묵한다","黙っている"),
  ("next","Next","Weiter","다음","次へ"),("log","Log","Verlauf","기록","履歴"),("back","Back","Zurück","뒤로","戻る"),("choose","Choose","Wählen","선택","決定"),("menu","Menu","Menü","메뉴","メニュー"),("sort","Sort","Sortieren","정렬","並べ替え"),
  ("shop","NIGHT KIOSK","NACHTKIOSK","야간 매점","夜の売店"),("sell","Sell the whistle","Pfeife verkaufen","호루라기 판매","笛を売る"),("shop+","In the bag: 98 of 99. After this purchase, the bag is full.","In der Tasche: 98 von 99. Danach ist die Tasche voll.","가방: 99개 중 98개. 하나 더 사면 가득 찬다.","かばん：99個中98個。あと一つでいっぱいになる。"),
  ("sure","This is the only whistle. The kiosk does not give it back.","Das ist die einzige Pfeife. Der Kiosk gibt sie nicht zurück.","하나뿐인 호루라기다. 매점은 돌려주지 않는다.","笛はこれしかない。売店は返してくれない。"),
  ("keep","Keep it","Behalten","그대로 둔다","手放さない"),("gone","Sell it","Verkaufen","판다","売る"),
  ("result","ALL CLEAR","KÜSTE KLAR","상황 종료","全員無事"),("level","Mara reaches level 100","Mara erreicht Stufe 100","마라 레벨 100 달성","マーラ レベル100"),("found","Found: Desalting tablets","Gefunden: Entsalzungstabletten","획득: 담수화 알약","入手：海水の脱塩剤")]
def words : Localization Lang String String where
  locales := langs
  keys := table.map (·.1)
  parameters := fun _ => []
  entries := table.flatMap fun (k,en,de,ko,ja) => [((Lang.en,k),[.literal en]),((.de,k),[.literal de]),((.ko,k),[.literal ko]),((.ja,k),[.literal ja])]
def say (l : Lang) (key : String) : String := match table.lookup key with
  | some (en,de,ko,ja) => match l with | .en => en | .de => de | .ko => ko | .ja => ja
  | none => key

/-! ## Buttons -/

def pad : Pad := [(.up,"↑"),(.down,"↓"),(.left,"←"),(.right,"→"),(.fastUp,"LT"),(.fastDown,"RT"),(.ok,"A"),(.back,"B"),(.key "menu","≡"),(.key "x","X"),(.key "y","Y"),(.key "l","LB"),(.key "r","RB")]
/-- A left-handed player moves the main buttons to the shoulders. -/
def lefty : Pad := [(.ok,"LB"),(.back,"LT"),(.key "l","A"),(.fastUp,"B")] ++ pad

/-! ## One view: width, language, text size, buttons, selected row and state -/

structure Ctx where
  width : Rat := 1920
  lang : Lang := .en
  scale : Rat := 1
  pad : Pad := pad
  row : Nat := 0
  /-- `full` shows the greatest numbers, `empty` shows a bag without entries. -/
  empty : Bool := false
  deriving Repr
variable (c : Ctx)

def Ctx.w (key : String) : String := say c.lang key
def Ctx.left : Rat := c.width/20+12
def Ctx.right : Rat := c.width*19/20-12
def face (n : String) : Face := (style.face? n).getD {size := 0}
/-- The room that a text needs in one line. -/
def Ctx.room (f text : String) : Rat := c.scale*(face f).width text
def Ctx.tall (f : String) (lines : Nat := 1) : Rat := c.scale*(face f).line*(face f).size*lines
def turnOf (n : String) : Rat := (style.turn? n).getD 0

def put (name : String) (shape : Shape) (fill : String) (order : Nat) (labels : List Label) (opens say : Option String := none) : Element :=
  {name, shape, fill := .flat fill, order, labels, opens, say}
/-- The name of the place on a tilted plate that is as wide as its text. -/
def Ctx.banner (text : String) (x y : Rat) (fill : String := "coral") : Element where
  name := "title"
  shape := .plate {at_ := ⟨x,y⟩, width := c.room "shout" text, height := c.tall "shout", turn := turnOf "kick"} 12
  fill := .flat fill
  order := 1
  labels := [{text, face := "shout", ink := "ink", at_ := ⟨x,y⟩, width := c.room "shout" text, turn := "kick"}]
/-- A slanted entry. The selected one steps to the right, takes the color of the choice and gets a pennant. -/
def Ctx.entry (i : Nat) (key value : String) (x y w : Rat) (locked : Bool := false) (h : Rat := 68) : List Element :=
  let on := i == c.row
  let x := if on then x+g "jump" else x
  let ink := if on then "ink" else "paper"
  let ty := y+(h-c.tall "body")/2
  [put key (.slant x y w h (g "lean")) (if on then "coral" else if locked then "slate" else "ink") (10+i) (opens := some key)
    (say := some s!"{c.w key} {value}{if locked then ". " ++ c.w "reason" else ""}")
    ([{text := c.w key, face := "body", ink, at_ := ⟨x+40,ty⟩, width := w-64-(if value == "" then 0 else c.room "body" value+24)}] ++
      if value == "" then [] else [{text := value, face := "body", ink, at_ := ⟨x+w-24,ty⟩, width := c.room "body" value, align := .right}])] ++
  if on then [{name := "pennant", shape := [[⟨x-44,y+8⟩,⟨x+2,y+h/2⟩,⟨x-44,y+h-8⟩]], fill := .flat "brass", needed := false}] else []
def Ctx.entries (l : List (String × String × Bool)) (x y w : Rat) : List Element := l.zipIdx.flatMap fun ((k,v,b),i) => c.entry i k v x (y+g "row"*i) w b
/-- A torn sheet of paper with a longer text. -/
def Ctx.sheet (key : String) (x y w : Rat) (lines : Nat) : Element where
  name := "sheet"
  shape := .box x y w (c.tall "body" lines+40) ++ .teeth x (y+c.tall "body" lines+40) (w/9) 26 9
  fill := .flat "paper"
  order := 40
  labels := [{text := c.w key, face := "body", ink := "ink", at_ := ⟨x+28,y+20⟩, width := w-56, lines}]
/-- The prompts at the lower border. Each one names the button of the current pad. -/
def Ctx.prompts (l : List (Cmd × String)) (x : Rat) (y : Rat := 954) : List Element :=
  (l.zipIdx.foldl (fun (s : Rat × List Element) ((cmd,key),i) =>
    let text := c.pad.hint cmd (c.w key)
    let w := c.room "note" text+36
    (s.1+w+14,s.2 ++ [put s!"prompt {key}" (.slant s.1 y w 58 10) "ink" (60+i) [{text, face := "note", ink := "paper", at_ := ⟨s.1+18,y+(58-c.tall "note")/2⟩, width := w}]])) (x,[])).2
/-- The radio host. The artist paints the picture inside of this outline. It takes part in the layout, but it carries no information. It keeps the
dark colors of the grounds, so the choice of the player stays the brightest thing. -/
def host (x : Rat) (flip : Bool := false) : Element :=
  let s : Rat := if flip then -1 else 1
  let piece (l : List (Rat × Rat)) : Convex := let l := l.map fun (a,b) => (⟨x+s*a,b⟩ : P); if flip then l.reverse else l
  {name := "host", needed := false, fill := .mix ["ink","dusk"], shape := [piece [(-90,150),(60,120),(130,240),(60,360),(-70,340)],piece [(-160,340),(170,330),(300,1080),(-280,1080)],piece [(150,420),(330,250),(370,290),(200,520)]]}
def slab (l : List (Rat × Rat)) (fill : String) : Element := {name := "slab " ++ fill, needed := false, shape := [l.map fun (x,y) => ⟨x,y⟩], fill := .flat fill}
def Ctx.money : Element :=
  let text := if c.empty then "¤ 0" else "¤ 9,999,999"
  let (w,h) := (c.room "head" text+60,c.tall "head"+20)
  put "money" (.slant (c.right-w-10) (936-h) w h 10) "ink" 50 [{text, face := "head", ink := "brass", at_ := ⟨c.right-w+20,936-h+(h-c.tall "head")/2⟩, width := w}]
def Ctx.screen (name back : String) (elements : List Element) : Screen :=
  {name, width := c.width, back := .flat back, elements, breaks := match c.lang with | .ja => .letters | _ => .spaces}

/-! ## Screens -/

/-- The common picture of a page with a list and a sheet. `list` is the place of the list and `sheet` that of the sheet. Some pages turn the order around. -/
def Ctx.listPage (name back title sheet : String) (rows : List (String × String × Bool)) (hints : List (Cmd × String)) (deco : List Element) (mirror : Bool := false) : Screen :=
  let wide := (c.right-c.left)*29/50
  let (x,sx) := if mirror then (c.right-wide-g "jump"-g "lean",c.left) else (c.left+48,c.left+48+wide+g "jump"+g "lean"+24)
  let sw := c.right-c.left-48-wide-g "jump"-g "lean"-24
  c.screen name back (deco ++ [c.banner title (c.left+10) 156] ++ [c.sheet sheet sx 420 sw 7] ++
    (if rows.isEmpty then [] else c.entries rows x 410 wide) ++ c.prompts hints c.left)
def nums (c : Ctx) (n : String) : String := if c.empty then "×1" else n

def titleScreen : Screen :=
  c.screen "title" "deep" ([slab [(0,700),(c.width,420),(c.width,1080),(0,1080)] "tide",host (c.right-330),c.banner (c.w "game") (c.left+10) 260] ++
    c.entries [("continue","",false),("new","",false),("settings","",false),("quit","",false)] (c.left+48) 560 (c.width*2/5) ++ c.prompts [(.ok,"choose")] c.left)
def fieldScreen : Screen :=
  let w := max (c.room "head" (c.w "date")) (c.room "body" (c.w "time"))+60
  let gw := c.room "body" (c.w "goal")+60
  c.screen "field" "fog" ([
    put "date" (.slant c.left 60 w 170 20) "ink" 1 [{text := c.w "date", face := "head", ink := "brass", at_ := ⟨c.left+28,66⟩, width := w},{text := c.w "time", face := "body", ink := "paper", at_ := ⟨c.left+28,166⟩, width := w}],
    put "goal" (.slant c.left 250 gw 72 20) "ink" 2 [{text := c.w "goal", face := "body", ink := "paper", at_ := ⟨c.left+28,286-c.tall "body"/2⟩, width := gw}]] ++
    c.prompts [(.key "menu","menu")] c.left)
def pauseRows : List (String × String × Bool) := ["items","skills","crew","gear","bonds","chart","settings"].map (·,"",false)
def pauseScreen : Screen :=
  c.screen "pause" "tide" ([slab [(c.width/2,0),(c.width,0),(c.width,1080),(c.width*7/10,1080)] "dusk",host (c.right-330),c.banner (c.w "pause") (c.left+10) 150] ++
    c.entries pauseRows (c.left+48) 390 (c.width/3) ++ [c.money] ++ c.prompts [(.ok,"choose"),(.back,"back"),(.key "y","gear"),(.key "x","items")] c.left)
def bag : List (String × String × Bool) := if c.empty then [] else [("tonic","×99",false),("tabs","×99",false),("flare","×12",false),("rope","×1",false),("tea","×99",false),("fuse","×8",false)]
def itemsScreen : Screen := c.listPage "items" "tide" (c.w "items") (if c.empty then "none" else "tonic+") (bag c) [(.ok,"choose"),(.back,"back"),(.key "x","sort")] [slab [(0,0),(c.width*2/5,0),(c.width/4,1080),(0,1080)] "deep"]
def skillsScreen : Screen := c.listPage "skills" "dusk" (c.w "skills") "arc+" [("arc","999",false),("howl","24",false),("undertow","60",false),("calm","18",false)] [(.ok,"choose"),(.back,"back")] [slab [(0,640),(c.width,380),(c.width,760),(0,1020)] "deep"] true
def crewRows : List (String × String × Bool) := [("mara","9999/9999",false),("odd","812/9999",false),("bea","9999/9999",false),("ren","0/9999",false)]
def crewScreen : Screen := c.listPage "crew" "deep" (c.w "crew") "crew+" crewRows [(.ok,"choose"),(.back,"back")] [slab [(0,0),(c.width,0),(c.width,360),(0,520)] "tide",slab [(0,860),(c.width,760),(c.width,1080),(0,1080)] "dusk"]
def gearScreen : Screen := c.listPage "gear" "deep" (c.w "gear") "hook+" [("hook","+164",false),("coat","+210",false),("whistle","+12",false)] [(.ok,"choose"),(.back,"back"),(.key "l","crew")] [slab [(c.width*3/5,0),(c.width,0),(c.width,1080),(c.width*9/20,1080)] "tide"] true
def bondsScreen : Screen := c.listPage "bonds" "dusk" (c.w "bonds") "bonds+" [("odd","10",false),("bea","7",false),("ren","2",false)] [(.ok,"choose"),(.back,"back")] [slab [(0,0),(c.width*7/10,0),(c.width*2/5,1080),(0,1080)] "fog"]
def chartScreen : Screen :=
  let w := c.width*3/10
  let place (i : Nat) (k : String) (x y : Rat) := c.entry i k "" (c.left+48+x*(c.right-c.left-110-w)) y w (k == "wreck")
  c.screen "chart" "deep" ([slab [(c.width/5,0),(c.width*4/5,0),(c.width,600),(c.width*3/5,1080),(c.width/10,1080)] "tide",c.banner (c.w "chart") (c.left+10) 156] ++
    place 0 "pier" 0 440 ++ place 1 "crane" (13/20) 390 ++ place 2 "light" 1 460 ++ place 3 "wreck" (7/10) 560 ++
    [c.sheet (if c.row == 3 then "reason" else "chart+") (c.left+10) 660 (c.width*3/5) 3] ++ c.prompts [(.ok,"choose"),(.back,"back")] c.left)
def settingsRows : List (String × String × Bool) := [("size",say c.lang "large",false),("motion",say c.lang "calm-",false),("hold",say c.lang "toggle",false),("speed",say c.lang "slow",false),("auto",say c.lang "off",false)]
def settingsScreen : Screen := c.listPage "settings" "tide" (c.w "settings") "settings+" (settingsRows c) [(.ok,"choose"),(.back,"back")] [slab [(0,540),(c.width,380),(c.width,1080),(0,1080)] "ink"]

/-- The bar of one member of the crew: name, health with its sign, and force. -/
def Ctx.card (i : Nat) (k hp sp : String) (hurt : Bool) : Element :=
  let w := (c.right-c.left-40)/4
  let x := c.left+(w+10)*i
  put s!"card {k}" (.slant x 800 (w-16) 130 16) "ink" (20+i) (say := some s!"{c.w k}, {hp}, {sp}") [
    {text := c.w k, face := "body", ink := "paper", at_ := ⟨x+24,804⟩, width := w-50},{text := (if hurt then "▼ " else "♥ ") ++ hp, face := "note", ink := if hurt then "loss" else "paper", at_ := ⟨x+20,870⟩, width := w-150},
    {text := sp, face := "note", ink := "brass", at_ := ⟨x+w-24,870⟩, width := 120, align := .right}]
/-- Six commands on six buttons. Their places follow the places of the buttons on the pad. -/
def commands : List (Cmd × String × Rat × Rat) := [(.ok,"strike",1/2,660),(.key "x","skills",0,540),(.key "y","items",1/2,420),(.key "l","guard",0,300),(.key "r","again",1/2,300),(.key "menu","flee",0,180)]
def battleScreen : Screen :=
  let w := c.width*6/25
  let x := c.right-2*w-g "lean"-10
  c.screen "battle" "dusk" ([slab [(0,0),(c.width*2/5,0),(c.width*3/10,1080),(0,1080)] "deep",slab [(c.width*3/5,0),(c.width,0),(c.width,1080),(c.width/2,1080)] "ink"] ++
    [put "foe" (.slant c.left 60 (max (c.room "head" (c.w "elder")) (c.room "body" (c.w "weak"))+70) 176 20) "ink" 1 [
      {text := c.w "elder", face := "head", ink := "paper", at_ := ⟨c.left+28,64⟩, width := c.width/2},{text := c.w "weak", face := "body", ink := "brass", at_ := ⟨c.left+28,168⟩, width := c.width/2}],
     put "turn" (.slant c.left 250 (c.room "note" (c.w "turn")+60) 62 12) "ink" 2 [{text := c.w "turn", face := "note", ink := "paper", at_ := ⟨c.left+26,281-c.tall "note"/2⟩, width := c.width/2}]] ++
    (commands.zipIdx.map fun ((cmd,k,u,y),i) =>
      put s!"command {k}" (.slant (x+2*u*(w+10)) y w 84 (g "lean")) (if cmd == .ok then "coral" else "tide") (10+i) (opens := some k) [{text := c.pad.hint cmd (c.w k), face := "body", ink := if cmd == .ok then "ink" else "paper", at_ := ⟨x+2*u*(w+10)+32,y+42-c.tall "body"/2⟩, width := w-44}]) ++
    [c.card 0 "mara" "9999" "999" false,c.card 1 "odd" "812" "999" true,c.card 2 "bea" "9999" "999" false,c.card 3 "ren" "0" "999" true])
/-- The target page keeps the weakness and the health of the crew in the picture. -/
def targetScreen : Screen :=
  let w := c.width*2/5
  {battleScreen c with name := "targets", elements := ((battleScreen c).elements.filter fun e => !e.name.startsWith "command") ++ c.entries [("enemy","♥ 9999",false),("elder","♥ 412",false)] (c.right-w-g "jump"-g "lean") 420 w ++ c.prompts [(.ok,"strike"),(.back,"back")] c.left}
/-- A line of a voice. With `empty`, the line has no choices, and the player only goes on. -/
def talkScreen : Screen :=
  let w := c.right-c.left-20
  let nw := c.room "head" (c.w "mara")
  c.screen "talk" "ink" ([slab [(0,0),(c.width,0),(c.width,700),(0,560)] "fog",host (c.left+330) true,
    put "speaker" (.plate {at_ := ⟨c.left+30,560⟩, width := nw, height := c.tall "head", turn := turnOf "nod"} 12) "brass" 1 [{text := c.w "mara", face := "head", ink := "ink", at_ := ⟨c.left+30,560⟩, width := nw, turn := "nod"}],
    put "box" (.slant c.left 680 w 250 20) "paper" 2 [{text := c.w "line", face := "body", ink := "ink", at_ := ⟨c.left+40,698⟩, width := w-90, lines := 4}]] ++
    (if c.empty then [] else c.entries [("c2","",false),("c1","",false),("c3","",false)] (c.right-c.width/2-60) 420 (c.width/2)) ++ c.prompts [(.ok,if c.empty then "next" else "choose"),(.key "y","log"),(.key "x","auto")] c.left)
def logScreen : Screen := c.screen "log" "fog" ([slab [(0,0),(c.width,0),(c.width,240),(0,400)] "tide",c.sheet "line" c.left 440 (c.right-c.left) 4] ++ c.prompts [(.back,"back")] c.left)
def shopScreen : Screen :=
  let s := c.listPage "shop" "fog" (c.w "shop") "shop+" [("tonic","¤ 120",false),("tabs","¤ 999,999",false),("fuse","¤ 80",false),("sell","¤ 5",false)] [(.ok,"choose"),(.back,"back")] [slab [(0,0),(c.width*3/10,0),(c.width*7/10,1080),(0,1080)] "ink"] true
  {s with elements := (s.elements.map fun e => if e.name == "title" then c.banner (c.w "shop") (c.left+10) 210 "brass" else e) ++ [c.money]}
def sureScreen : Screen :=
  c.screen "sure" "ink" ([slab [(0,300),(c.width,180),(c.width,820),(0,940)] "loss",c.sheet "sure" (c.left+60) 330 (c.right-c.left-160) 3] ++ c.entries [("keep","",false),("gone","",false)] (c.left+c.width/4) 640 (c.width/3) ++ c.prompts [(.ok,"choose"),(.back,"back")] c.left)
def resultScreen : Screen :=
  let l : List (String × String × String) := [("money","brass",if c.empty then "¤ +5" else "¤ +999,999"),("level","paper",c.w "level"),("found","brass",c.w "found")]
  c.screen "result" "tide" ([slab [(c.width*11/20,0),(c.width,0),(c.width,1080),(c.width*7/20,1080)] "ink",slab [(0,820),(c.width/3,1080),(0,1080)] "dusk",host (c.right-330),c.banner (c.w "result") (c.left+10) 170 "brass"] ++
    (l.zipIdx.map fun ((n,ink,text),i) => let w := c.room "body" text+90
      put n (.slant (c.left+40*i) (460+110*i) w 86 (g "lean")) "ink" (10+i) [{text, face := "body", ink, at_ := ⟨c.left+40*i+44,503+110*i-c.tall "body"/2⟩, width := w}]) ++
    c.prompts [(.ok,"next")] c.left)

def views : List Rat := [1920,1728,2520]
def ctxs : List Ctx := views.flatMap fun width => langs.flatMap fun lang => [(1 : Rat),6/5].flatMap fun scale => [(0,false),(1,true),(3,false),(5,false)].map fun (row,empty) => {width,lang,scale,row,empty}
def screens (c : Ctx) : List Screen := [titleScreen c,fieldScreen c,pauseScreen c,itemsScreen c,skillsScreen c,crewScreen c,gearScreen c,bondsScreen c,chartScreen c,settingsScreen c,battleScreen c,targetScreen c,talkScreen c,logScreen c,shopScreen c,sureScreen c,resultScreen c]

/-! ## Pages and buttons -/

def go (page : String) (name : String := page) : Entry := {name, does := .go page}
def act (name : String) (closes : Nat := 0) : Entry := {name, does := .act name closes}
def people (closes : Nat) : List Entry := ["mara","odd","bea","ren"].map fun n => act s!"help {n}" closes
def page (name : String) (entries : List Entry) (keys : List (Cmd × Entry) := []) : Page := {name, entries, keys}
/-- A place where the game puts the player. Nothing lies behind it. -/
def place (name : String) (entries : List Entry) (keys : List (Cmd × Entry) := []) : Page := {name, entries, keys, closes := false, empty := "You are outside."}
def sure : Page := {page "sure" [act "keep" 1,{act "gone" 1 with harm := true}] with asks := true, remembers := false}
/-- The player presses the same button for the next line and for a choice. So the first choice only repeats the scene, and the final ones follow. -/
def talk (order : List Entry := [act "c2",{act "c1" with harm := true},{act "c3" with harm := true}]) : Page :=
  {place "talk" order [(.key "y",go "log"),(.key "x",act "auto")] with asks := true, remembers := false}
def battle : Page := place "battle" [go "targets" "strike"] [(.key "x",go "cast" "skills"),(.key "y",go "pockets" "items"),(.key "l",act "guard"),(.key "r",act "again"),(.key "menu",act "flee")]
def pauseKeys : List (Cmd × Entry) := [(.key "y",go "gear"),(.key "x",go "items")]
def goods (full : Bool) (buy : String) : Entry := {act buy with locked := if full then some "The bag holds 99 of this kind." else none}
def nav (full : Bool := false) (shortcuts : List (Cmd × Entry) := pauseKeys) (choices : Page := talk) : Nav where
  roots := ["title","field","battle","line","talk","shop","result"]
  pages := [place "title" [{name := "continue", does := .turn "field"},{name := "new", does := .turn "field"},go "settings",act "quit"],
    place "field" [] [(.key "menu",go "pause")],page "pause" (pauseRows.map fun r => go r.1) shortcuts,
    page "items" (["tonic","tabs","flare","rope","tea","fuse"].map (go "who" ·)) [(.key "x",act "sort")],page "who" (people 1),
    page "skills" [go "who" "calm"],page "crew" (["mara","odd","bea","ren"].map fun n => act s!"look at {n}"),page "gear" (["hook","coat","whistle"].map (go "wear" ·)) [(.key "l",{name := "crew", does := .turn "crew"})],
    page "wear" [act "wear hook" 1,act "wear coat" 1],page "bonds" [act "call odd",act "call bea",act "call ren"],
    page "chart" [act "sail pier" 2,act "sail crane" 2,act "sail light" 2,{act "sail wreck" with locked := some "The storm has closed the wreck until Friday."}],
    page "settings" (["size","motion","hold","speed","auto"].map (act ·)),
    battle,page "targets" [act "hit crab" 1,act "hit bell" 1],page "cast" (["arc","howl","undertow","calm"].map (go "aim" ·)),page "aim" [act "cast crab" 2,act "cast bell" 2],
    page "pockets" (["tonic","tabs"].map (go "patient" ·)),page "patient" (people 2),
    place "line" [{name := "next", does := .turn "talk"}] [(.key "y",go "log"),(.key "x",act "auto")],choices,{page "log" [] with empty := "The log has one line."},
    {place "shop" [goods full "buy tonic",goods full "buy tabs",act "buy fuse",go "sure" "sell"] with closes := false, keys := [(.back,{name := "leave", does := .turn "field"})]},sure,
    place "result" [{name := "next", does := .turn "field"}]]
/-- The bag before the first find. -/
def bare : Nav := let n := nav; {n with pages := n.pages.map fun p => if p.name == "items" then {p with entries := [], empty := "The bag is empty."} else p}
/-- The screen of each page that lists buttons. Some pages of the flow use the picture of another page with other words. -/
def pictures (c : Ctx) : List (String × Screen) := (screens c).map (fun s => (s.name,s)) ++ [("line",talkScreen {c with empty := true}),("who",crewScreen c),("wear",gearScreen c),("cast",skillsScreen c),("aim",targetScreen c),
  ("pockets",itemsScreen c),("patient",crewScreen c)]
def unprompted (p : Pad) : List (String × List Cmd) :=
  (nav.pages.filterMap fun q => ((pictures {pad := p}).lookup q.name).map fun s => (q.name,p.unhinted q s)).filter (!·.2.isEmpty)

/-! ## Tasks. Limits are choices of the designer. -/

structure Task where
  what : String
  start : String
  goal : List String
  ends : Option String := none
  presses : Nat
  seconds : Float
def keys : List Cmd := [.up,.down,.ok,.back,.key "menu",.key "x",.key "y",.key "l",.key "r"]
def tasks : List Task := [
  {what := "Heal Mara with a tonic", start := "field", goal := ["help mara"], presses := 4, seconds := 3},
  {what := "Heal two people and walk on", start := "field", goal := ["help mara","help odd"], ends := some "field", presses := 9, seconds := 5},
  {what := "Put on the coat", start := "field", goal := ["wear coat"], presses := 6, seconds := 3.5},
  {what := "Hit the second enemy", start := "battle", goal := ["hit bell"], presses := 3, seconds := 2.5},
  {what := "Strike a weak point again", start := "battle", goal := ["again"], presses := 1, seconds := 1.7},
  {what := "Arc lamp on the second enemy", start := "battle", goal := ["cast bell"], presses := 4, seconds := 3},
  {what := "Buy two tonics", start := "shop", goal := ["buy tonic","buy tonic"], presses := 2, seconds := 2}]
def player : Player := {}
def way (n : Nav) (t : Task) : Option (List Cmd) := n.quickest (n.start t.start) t.goal t.ends keys
/-- The seconds that a menu without input during its motion adds after each new page. -/
def waits : Answer → Float | .opened _ | .turned _ | .closed => (style.time "slide"+7).toFloat/60 | _ => 0
/-- The menu accepts input during its motion, so nothing waits. -/
def still : Answer → Float := fun _ => 0
def keeps (n : Nav) (wait : Answer → Float) (t : Task) (l : List Cmd) : Bool :=
  l.length ≤ t.presses && player.seconds (n.answers (n.start t.start) l) false wait ≤ t.seconds
/-- The tasks that break a limit or that the search cannot do. -/
def slow (n : Nav) (wait : Answer → Float) : List String := (tasks.filter fun t => !(way n t).any (keeps n wait t)).map (·.what)
/-- The second visit in one fight: the menu remembers the skill and the enemy. -/
def secondCast (n : Nav) : Option Nat := do
  let a := n.play (n.start "battle") (← n.quickest (n.start "battle") ["cast bell"] none keys)
  return (← n.quickest a ["cast bell"] none keys).length

/-! ## Input in motion. A practiced player presses a button each 5 ticks and never looks. -/

def policy : Policy := .cut
def blind : List Cmd := [.key "menu",.key "x",.down,.down,.ok,.down,.ok,.back,.back,.key "menu",.key "y",.down,.ok,.down,.ok]
def typed (p : Policy) (gap : Nat) : Desk At Cmd :=
  .run (fun a c => (nav.press a c).2) (fun a c => match (nav.press a c).1 with | .opened _ | .turned _ | .closed => style.time "slide"+7 | _ => 0) p {state := nav.start "field"} (blind.zipIdx.map fun (c,i) => (i*gap,c))
theorem no_press_lost (step : At → Cmd → At) (len : At → Cmd → Nat) (l : List (Nat × Cmd)) (d : Desk At Cmd) :
    (Desk.run step len .cut d l).settle step = (l.map (·.2)).foldl step (d.settle step) := Desk.same_end _ _ _ _ _ (Desk.cut_keeps _ _ _ _)

/-! ## Motion -/

/-- Rows come from the left one after another, the title from above and the sheet from the right. The ground changes at once. -/
def turnPage (a b : Screen) (gap : Nat := style.time "step") (calm : Bool := false) : Change where
  old := a
  new := b
  enter := if calm then [] else Track.stagger ((b.elements.filter (·.opens.isSome)).map (·.name)) ⟨-b.width*3/4,0⟩ gap (style.time "slide") ++
    ((b.elements.filter fun e => e.name == "title").map fun e => {element := e.name, from_ := ⟨0,-420⟩, len := style.time "slide"}) ++
    ((b.elements.filter fun e => e.name == "sheet").map fun e => {element := e.name, from_ := ⟨b.width,0⟩, len := style.time "slide"}) ++
    ((b.elements.filter fun e => e.name == "pennant").map fun e => {element := e.name, delay := style.time "slide"+7, pops := true})
/-- A signal flag flies over the picture when the place changes. -/
def flag (a b : Screen) (swap : Nat := style.time "wipe"/2) (wide : Rat := 1000) : Change where
  old := a
  new := b
  swap
  wipe := some {shape := .slant (-wide/2) 0 (a.width+wide) 1080 400, fill := .mix ["coral","ink"], from_ := ⟨-(a.width+wide),0⟩, to_ := ⟨a.width+wide,0⟩, len := style.time "wipe"}
def pageTurns (c : Ctx) : List (Screen × Screen) :=
  let p := pauseScreen c
  [(p,itemsScreen c),(p,skillsScreen c),(p,crewScreen c),(p,gearScreen c),(p,bondsScreen c),(p,chartScreen c),(p,settingsScreen c),(itemsScreen c,p),(gearScreen c,crewScreen c),(battleScreen c,targetScreen c),(battleScreen c,skillsScreen c),(fieldScreen c,p),(shopScreen c,sureScreen c)]
def places (c : Ctx) : List (Screen × Screen) := [(titleScreen c,fieldScreen c),(fieldScreen c,battleScreen c),(battleScreen c,resultScreen c),(resultScreen c,fieldScreen c)]
/-- The first enemy can hurt Oddvar soon after the start of the fight. The player must see the card for half a second. -/
def firstHit (at_ : Nat) (c : Ctx := {}) : News := ⟨"health of Oddvar",(((battleScreen c).element? "card odd").map (·.shape.flatten)).getD [],at_,30⟩

/-! ## Flashes -/

/-- The color at each sample point while the player flips between two pages with one press each `press` ticks. The menu shows at most one new page each `hold` ticks, but it
acts on each press at once. A pattern counts with its first color. -/
def flips (a b : Screen) (press : Nat) (hold : Nat := style.time "hold") (cols : Nat := 24) (rows : Nat := 14) : Flash.Report :=
  let color (s : Screen) (p : P) : RGB := (((s.paint p).colors.head?).bind style.color?).getD ⟨0,0,0⟩
  let shown := Flash.paced hold 0 ((List.range 25).map (·*press))
  Flash.report ((List.range rows).flatMap fun j : Nat => (List.range cols).map fun i : Nat =>
    let p : P := ⟨a.width*(2*i+1)/(2*cols),a.height*(2*j+1)/(2*rows)⟩
    let (x,y) := (color a p,color b p)
    shown.map fun t => (t,if (t/press)%2 == 0 then x else y)) 60
def tv : Device := {name := "television of 55 inches", height := 68, distance := 270, arc := 16}
def monitor : Device := {name := "monitor of 27 inches", height := 33.6, distance := 65, arc := 16}
def handheld : Device := {name := "handheld of 7 inches", height := 9.4, distance := 35, arc := 16}
def devices : List Device := [tv,monitor,handheld]

/-! ## Answers, sound and text speed -/

def replies : List Reply := [⟨"moved","tick","the pennant jumps",1⟩,⟨"edge","thud","the row shakes",1⟩,⟨"opened","flag","the rows fly in",1⟩,⟨"turned","flag","the rows fly in",1⟩,
  ⟨"closed","fold","the rows of the last page fly in",1⟩,⟨"did","horn","the row flashes once in brass",2⟩,⟨"refused","thud","the row shakes and shows the reason",1⟩]
/-- A held direction moves the cursor once in this number of ticks. -/
def repeats : Nat := 5
/-- The automatic text waits this long, in seconds, for a line of a language. The speeds are for slow readers, in letters per second. They are assumptions. -/
def patience (l : Lang) (line : String) (slowest : Lang → Rat := fun | .en | .de => 10 | .ko => 6 | .ja => 5) : Rat := 2+line.length/slowest l
/-- The game starts with automatic text off. An exact tap or a hold is never necessary: each command works with one press. -/
def defaults : List (String × Bool) := [("automatic text",false),("hold to confirm",false),("calm motion",false)]

/-! ## Combined checks -/

def spread {A : Type} (l : List A) (f : A → Bool) : Bool := (l.map fun x => Task.spawn fun _ => f x).all (·.get)
def flaws (s : Screen) (c : Ctx) : List Screen.Fault := s.faults look {scale := c.scale}
/-- German names with fixed plates of an early draft. -/
def tight (c : Ctx) : Screen := c.screen "tight" "tide" (c.entries [("tonic","×99",false)] c.left 400 560)
/-- A sheet that lies over the health of the crew. -/
def sloppy (c : Ctx) : Screen := {battleScreen c with elements := (battleScreen c).elements ++ [c.sheet "arc+" (c.left+20) 700 700 3]}
def lists (c : Ctx) : List Screen := [titleScreen c,pauseScreen c,itemsScreen c,skillsScreen c,crewScreen c,gearScreen c,bondsScreen c,chartScreen c,settingsScreen c,targetScreen c,talkScreen c,shopScreen c,sureScreen c]
/-- The selected entry of each list differs from the same entry without the cursor in more than its color. -/
def clearCursor (l : Ctx → List Screen) : Bool := ((l {row := 1}).zip (l {row := 0})).all fun (a,b) => match (a.elements.filterMap (·.opens))[1]? with
  | some e => (a.marks b e).any fun | .shape | .extra _ => true | _ => false
  | none => false
/-- An early draft marked the choice with a color only. -/
def onlyPaint (c : Ctx) : List Screen := [c.screen "paint" "tide" ((pauseScreen c).elements.filterMap fun e => if e.opens.isSome then
  some {e with shape := e.shape.shift ⟨if e.fill == .flat "coral" then -g "jump" else 0,0⟩} else none)]
def uses : List (String × List String) := [("slate",["wreck"]),("loss",["card","slab loss"]),("fog",["back","slab fog"])]
def chosen (s : Screen) : Nat := s.elements.countP fun e => e.opens.isSome && e.fill == .flat "coral"
def eye (s : Screen) (entry : String) : List String := (s.pull style [entry]).map (·.1)
def wide : Rat := 1920*1080
/-- The flashes for five speeds of the player, from 15 to 6 presses in a second. -/
def steady (hold : Nat) (d : Device) : Bool := (pageTurns {}).all fun (a,b) => [4,5,6,7,10].all fun press => (flips a b press hold).safe d wide

def fight (swap : Nat := style.time "wipe"/2) (wide : Rat := 1000) : Change := flag (fieldScreen {}) (battleScreen {}) swap wide

/-! ## The first evening of a new player. The times and the strain are estimates of the designer. -/

def flow : Flow := {beats := [
  {name := "Harbor", seconds := 40, role := .story, strain := 0, story := "A ferry calls for help on a dead channel.", art := ["title","radio noise","rain"], reward := "the radio van"},
  {name := "First tonic", seconds := 20, role := .teach, skill := "open the bag with one button", strain := 1, art := ["pause page","kelp tonic"], reward := "Mara is well again"},
  {name := "Lantern crab", seconds := 45, role := .teach, skill := "hit a weak point again", strain := 2, art := ["battle page","crab","bell"], reward := "a brass whistle"},
  {name := "On air", seconds := 40, role := .rest, strain := 0, art := ["talk page","song"], story := "Oddvar once sailed on this ferry.", reward := "a new song"},
  {name := "Drowned bell", seconds := 60, role := .test, skill := "hit a weak point again", strain := 4, art := ["bell","result page"], reward := "level 2"},
  {name := "Wounds", seconds := 15, role := .test, skill := "open the bag with one button", strain := 2, art := ["crew page"], reward := "Oddvar talks"}]}
def bestOf (n : Nav) (what : String) : Option Float := (tasks.find? (·.what == what)).bind fun t => (way n t).map fun l => player.seconds (n.answers (n.start t.start) l)
def measures : List Flow.Measure := [{beat := "First tonic", best := bestOf nav "Heal Mara with a tonic"},{beat := "Wounds", best := bestOf nav "Heal two people and walk on"},
  {beat := "Lantern crab", best := (bestOf nav "Arc lamp on the second enemy").map (6*·)},{beat := "Drowned bell", best := (bestOf nav "Strike a weak point again").map (9*·)}]

def brief : List (Brief Nat) := [
  ⟨1,"Style system",[``style,``uses],[
    .sample "No token repeats a name, a value or a meaning, and the sizes and angles keep their limits" (style.faults == []),
    .sample "A name leaned by 13 degrees is too steep" (Style.faults {style with turns := style.turns ++ [t "tip" (23/200) "a joke"]} matches [.steep "tip" _]),
    .sample "The colors of a locked thing, of a loss and of the town appear nowhere else" ((screens {}).all fun s => s.misused uses == []),
    .sample "Players with a color vision deficiency can tell the important pairs apart" (style.confused rivals 25 == []),
    .review "Put all screens on one wall. Ask artists and players whether they look like one bold game, and which game they remember."]⟩,
  ⟨2,"Shapes and text",[``screens],[
    .sample "Each text lies in its slanted plate and has contrast on each color of its ground" ((screens {}).all fun s => flaws s {} == []),
    .sample "A sheet over the health of the crew is found" ((flaws (sloppy {}) {}).contains (.covered "card odd" "sheet"))]⟩,
  ⟨3,"Languages and longest texts",[``words,``ctxs],[
    .sample "Each text exists in four languages" (words.issues == []),
    .sample "The longest texts and the greatest numbers fit in 96 views" (spread ctxs fun c => (screens c).all fun s => flaws s c == []),
    .sample "The early plates cut a German name at the large text size" (flaws (tight {lang := .de, scale := 6/5}) {scale := 6/5} == [.cut "tonic" "Seetang-Stärkungsmittel"] && flaws (tight {}) {} == []),
    .review "Ask native speakers to read each screen on the device. Measure the final fonts and replace the widths of the design."]⟩,
  ⟨4,"Aspect ratios",[``views],[
    .sample "Each screen fits on a picture of 16:9, 16:10 and 21:9" (views.length == 3 && views.all fun width => (screens {width}).all fun s => flaws s {width} == [])]⟩,
  ⟨5,"Reading distance",[``devices],[
    .sample "Capital letters keep 16 minutes of arc on the television, the monitor and the handheld" (devices.all fun d => d.small style == []),
    .review "Sit three meters away from a television and read the smallest prompts aloud."]⟩,
  ⟨6,"First glance",[``eye],[
    .sample "Three tenths of the picture differ between any two places. Only the target page looks like its fight" ((Screen.alike (screens {}) (3/10)).map (fun x => (x.1,x.2.1)) == [("battle","targets")]),
    .sample "On the pause page the selected entry pulls more than the host and each other entry" ((eye (pauseScreen {}) "items").take 2 == ["title","items"]),
    .review "Show each screen for a quarter of a second. Ask players for the place and for the thing that they saw first."]⟩,
  ⟨7,"Selected entry",[``Ctx.entry],[
    .sample "The selected entry of each list changes its shape or gets a pennant" (clearCursor lists),
    .sample "A mark by color alone is found" (!clearCursor onlyPaint),
    .sample "Exactly one entry of each list has the color of the choice" ((lists {}).all fun s => chosen s == 1),
    .sample "A slow change of the row color would lose the text on its way, so the color must jump" (!look.clearRamp "paper" "ink" "coral" (9/2) && look.clear "paper" "ink" (9/2) && look.clear "ink" "coral" (9/2))]⟩,
  ⟨8,"Ways through the pages",[``nav,``Nav.way_back],[
    .sample "No page is a trap, no button is silent and no loss comes by habit" (nav.faults == []),
    .sample "Two presses of the same button would choose a final answer in the first draft of the talk" ((nav (choices := talk [{act "c1" with harm := true},act "c2"])).faults == [.habit "talk" "c1",.eager "talk"])]⟩,
  ⟨9,"Task times",[``tasks,``player],[
    .sample "Each frequent task keeps its limit of presses and seconds" (slow nav still == []),
    .sample "Without direct buttons the coat takes too long" (slow (nav (shortcuts := [])) still == ["Put on the coat"]),
    .sample "The second cast in a fight needs one press less, because the cursor remembers the enemy" (secondCast nav == some 3),
    .review "Measure the times of five practiced players and of five new ones, and count their errors."]⟩,
  ⟨10,"Input in motion",[``policy,``no_press_lost],[
    .sample "Presses each 5 ticks lead where slow presses lead" ((typed policy 5).lost == 0 && (typed policy 5).settle (fun a c => (nav.press a c).2) == nav.play (nav.start "field") blind),
    .sample "A menu that ignores presses during its motion loses 8 of 15" ((typed .drop 5).lost == 8),
    .sample "A queue of two presses still loses 6" ((typed (.queue 2) 5).lost == 6),
    .sample "Waiting for each page would break the limits of three tasks" ((slow nav waits).length == 3)]⟩,
  ⟨11,"Motion between screens",[``turnPage,``flag,``Glide.settles],[
    .sample "Each page rests after at most 18 ticks, and no text loses its contrast on the way" ((pageTurns {}).all fun (a,b) => (turnPage a b).faults look 18 == []),
    .sample "The flag covers the whole picture when the place changes" ((places {}).all fun (a,b) => (flag a b).faults look 24 == []),
    .sample "A narrow flag shows the jump of the picture" (((fight 12 200).faults look 24).contains .gap),
    .sample "The first hit on Oddvar waits until the flag has passed" ((fight).faults look 24 [firstHit 24] == [] && (fight).faults look 24 [firstHit 14] == [.hidden "health of Oddvar" 14]),
    .sample "Calm motion has no ticks of motion" ((pageTurns {}).all fun (a,b) => (turnPage a b 1 true).len == 0),
    .review "Play the slides in a prototype. Ask whether they feel like a hit or like a delay."]⟩,
  ⟨12,"Flashes",[``steady,``flips],[
    .sample "Fast flips between pages stay below the flash threshold on each device" (devices.all (steady (style.time "hold"))),
    .sample "Without a shortest life of a picture, fast flips break it on each device" (!devices.any (steady 0)),
    .review "Test a recording of the finished menu with a tool for photosensitive epilepsy."]⟩,
  ⟨13,"Answers to input",[``replies],[
    .sample "Each kind of press has a sound and a picture within 6 ticks, and a refusal sounds different" (Reply.faults replies style 6 == []),
    .sample "A held direction never stacks the sound of the cursor" (piled ((style.sound? "tick").getD 99) repeats == 1),
    .sample "The horn would stack at that speed, so the cursor must not use it" (1 < piled ((style.sound? "horn").getD 0) repeats)]⟩,
  ⟨14,"Buttons and prompts",[``pad,``lefty],[
    .sample "Each direct button has a prompt on its page, also after a change of the buttons" (unprompted pad == [] && unprompted lefty == []),
    .sample "No page needs one button for two commands" (nav.pages.all fun p => pad.broken p == [] && lefty.broken p == [])]⟩,
  ⟨15,"Screen reader",[``Ctx.screen],[
    .sample "The reader says the page, then the entries, the sheet and the buttons" ((itemsScreen {}).spoken.take 2 == ["Items","Kelp tonic ×99"] && (itemsScreen {}).spoken.getLast? == some "X Sort"),
    .sample "A locked place tells its reason" ((chartScreen {}).spoken.any (·.endsWith (say .en "reason"))),
    .review "Play one evening with the screen reader and without a picture."]⟩,
  ⟨16,"Special states",[``bare,``sure],[
    .sample "The empty bag explains itself and opens nothing" (bare.faults == [] && (bare.answers (bare.start "field") [.key "menu",.ok,.ok]).getLast? == some (.refused "The bag is empty.")),
    .sample "A full bag refuses with a reason" (((nav true).press ((nav true).start "shop") .ok).1 == .refused "The bag holds 99 of this kind."),
    .sample "Two fast presses never sell the only whistle" ((nav.answers (nav.start "shop") [.down,.down,.down,.ok,.ok]).getLast? == some (.did "keep"))]⟩,
  ⟨17,"Battle commands",[``battle,``commands],[
    .sample "Six commands lie on six buttons, and the target page still shows the weak point and the health" ((commands.map (·.1)).eraseDups.length == 6 && ["foe","turn","card mara","card odd","card bea","card ren"].all fun n => ((targetScreen {}).element? n).isSome),
    .sample "The buttons of the picture do what the page does" (commands.all fun (c,k,_,_) => (nav.press (nav.start "battle") c).1 matches .opened _ | .did _ && ((battleScreen {}).element? s!"command {k}").isSome),
    .review "Let players win three fights. Ask for the command on each button without the picture."]⟩,
  ⟨18,"Dialogue and text speed",[``talk,``patience,``defaults],[
    .sample "Automatic text waits at least eight seconds for the long line in each language, and it is off at first" ((langs.all fun l => 8 ≤ patience l (say l "line")) && defaults.lookup "automatic text" == some false),
    .sample "The log is one press away and one press back" ((nav.play (nav.start "talk") [.key "y",.back]).stack == [("talk",0)])]⟩,
  ⟨19,"First evening",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulated tasks are shorter than each beat" ((flow.clashes measures).all (· matches .long ..))]⟩]

/-! ## Aims. No person has used this menu yet, so no aim is confirmed. -/

def version : String := Brief.version (style,nav,screens {},(pageTurns {}).map fun (a,b) => (turnPage a b).enter)
def fit : Brief.Basis := .fitted "The limit repeats a result of the calculation."
def choice : Brief.Basis := .assumed "The limit is a choice of the designer."
def rule (names : List Lean.Name) (why : String) : Brief.Basis := .derived names why
def aim (key : Nat) (player : String) (bases : List (String × Brief.Basis)) (gaps : List String := []) : Brief.Aim Nat := ⟨key,player,bases.map fun (s,b) => .limit s b,gaps⟩
def aims : List (Brief.Aim Nat) := [
  aim 1 "Knows this game from any picture of its menu." [("No token repeats a name, a value or a meaning, and the sizes and angles keep their limits",choice),("A name leaned by 13 degrees is too steep",fit),
    ("The colors of a locked thing, of a loss and of the town appear nowhere else",rule [``style] "Each color has one meaning."),("Players with a color vision deficiency can tell the important pairs apart",choice)]
    ["No calculation can tell whether the style is bold, new or beautiful."],
  aim 2 "Reads each text at once, although no plate stands upright." [("Each text lies in its slanted plate and has contrast on each color of its ground",.reported "WCAG 2.1, criterion 1.4.3" "Text needs a contrast of 4.5, and large text 3."),("A sheet over the health of the crew is found",fit)],
  aim 3 "Gets the same menu in each language." [("Each text exists in four languages",rule [``langs] "The game supports four languages."),("The longest texts and the greatest numbers fit in 96 views",choice),("The early plates cut a German name at the large text size",fit)]
    ["The widths of the letters are assumptions until a font is chosen."],
  aim 4 "Sees the whole menu on each device." [("Each screen fits on a picture of 16:9, 16:10 and 21:9",choice)],
  aim 5 "Reads the prompts from the sofa." [("Capital letters keep 16 minutes of arc on the television, the monitor and the handheld",choice)],
  aim 6 "Knows the place from one glance." [("Three tenths of the picture differ between any two places. Only the target page looks like its fight",choice),("On the pause page the selected entry pulls more than the host and each other entry",choice)],
  aim 7 "Never searches for the cursor." [("The selected entry of each list changes its shape or gets a pennant",choice),("A mark by color alone is found",fit),("Exactly one entry of each list has the color of the choice",rule [``style] "The color stands for the choice."),
    ("A slow change of the row color would lose the text on its way, so the color must jump",rule [``style] "The row and its text swap light and dark.")],
  aim 8 "Dares to press fast, because nothing is lost by habit." [("No page is a trap, no button is silent and no loss comes by habit",choice),("Two presses of the same button would choose a final answer in the first draft of the talk",fit)],
  aim 9 "Heals, dresses and strikes without a thought about the menu." [("Each frequent task keeps its limit of presses and seconds",choice),("Without direct buttons the coat takes too long",fit),("The second cast in a fight needs one press less, because the cursor remembers the enemy",fit)]
    ["The seconds come from a keystroke model for a desktop keyboard. No player with a gamepad has confirmed them."],
  aim 10 "Never waits for the menu." [("Presses each 5 ticks lead where slow presses lead",rule [``policy] "The menu cuts its motion short."),("A menu that ignores presses during its motion loses 8 of 15",fit),("A queue of two presses still loses 6",fit),("Waiting for each page would break the limits of three tasks",fit)],
  aim 11 "Feels each page land like a stamp." [("Each page rests after at most 18 ticks, and no text loses its contrast on the way",choice),("The flag covers the whole picture when the place changes",rule [``flag] "The picture changes behind the flag."),("A narrow flag shows the jump of the picture",fit),
    ("The first hit on Oddvar waits until the flag has passed",choice),("Calm motion has no ticks of motion",rule [``turnPage] "The setting removes each slide.")],
  aim 12 "Plays without a risk from flashes." [("Fast flips between pages stay below the flash threshold on each device",.reported "WCAG 2.1, criterion 2.3.1" "At most three flashes in a second, or a small flashing area."),("Without a shortest life of a picture, fast flips break it on each device",fit)]
    ["The check follows a grid of 24 by 14 points and no cursor that jumps between two rows."],
  aim 13 "Hears and sees each press." [("Each kind of press has a sound and a picture within 6 ticks, and a refusal sounds different",choice),("A held direction never stacks the sound of the cursor",choice),("The horn would stack at that speed, so the cursor must not use it",fit)],
  aim 14 "Finds each command after any change of the buttons." [("Each direct button has a prompt on its page, also after a change of the buttons",rule [``nav] "The pages list the direct buttons."),("No page needs one button for two commands",rule [``nav] "The pages list the direct buttons.")],
  aim 15 "Plays the menu without the picture." [("The reader says the page, then the entries, the sheet and the buttons",choice),("A locked place tells its reason",rule [``nav] "The place refuses.")],
  aim 16 "Understands each refusal and loses nothing by accident." [("The empty bag explains itself and opens nothing",choice),("A full bag refuses with a reason",choice),("Two fast presses never sell the only whistle",choice)],
  aim 17 "Gives a command with one press and knows why." [("Six commands lie on six buttons, and the target page still shows the weak point and the health",choice),("The buttons of the picture do what the page does",rule [``commands,``battle] "Both lists describe one page.")],
  aim 18 "Reads at the speed that fits." [("Automatic text waits at least eight seconds for the long line in each language, and it is off at first",fit),("The log is one press away and one press back",choice)],
  aim 19 "Wants to open the menu once more just to see it move." [] (flow.gaps ++ (flow.clashes measures).map (·.describe))]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 19) rows
  guardBriefSamples rows ``brief (tries := 200) (tools := [``flaws,``spread,``flips,``turnOf,``wide,``player,``fight,``firstHit])
    (broken := [("Presses each 5 ticks lead where slow presses lead",(typed .drop 5).lost == 0),
      ("Calm motion has no ticks of motion",(pageTurns {}).all fun (a,b) => (turnPage a b 1 false).len == 0),
      ("Three tenths of the picture differ between any two places. Only the target page looks like its fight",(Screen.alike (screens {} ++ [{pauseScreen {row := 1} with name := "copy"}]) (3/10)).length == 1),
      ("The longest texts and the greatest numbers fit in 96 views",ctxs.all fun c => flaws (tight c) c == []),("Fast flips between pages stay below the flash threshold on each device",devices.all (steady 2))])
  guardBriefMap rows (Brief.InterfaceTopic.menus ++ Brief.InterfaceTopic.battle ++ Brief.InterfaceTopic.talk ++ Brief.MapTopic.direction) [("Style system",[1]),("Shapes and text",[2]),("Languages and longest texts",[3]),("Aspect ratios",[4]),
    ("Reading distance",[5]),("First glance",[6]),("Selected entry",[7]),("Ways through the pages",[8]),("Task times",[9]),("Input in motion",[10]),("Motion between screens",[11]),("Flashes",[12]),("Answers to input",[13]),("Buttons and prompts",[14]),
    ("Screen reader",[15]),("Special states",[16]),("Battle commands",[17]),("Dialogue and text speed",[18]),("Flow of play",[19])]
  guardBriefFlow aims 19 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 19)
end GamelibTest.UndertowSignal
